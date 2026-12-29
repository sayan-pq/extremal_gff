"""Render the paper's proof plan and attach the corresponding Lean declarations."""
from graphlib import TopologicalSorter
from pathlib import Path
from html import escape
import json
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
DOCS = ROOT / 'docs'
# id, status, reference, short title, prerequisites, Lean names, paper page, note
nodes = [
    ('decay', 'checked', 'Lemma 2.4', 'Lattice decay', '', 'lemma_2_4 lazyLatticeGaussianComparison Lemma24 lemma_2_4_of_green_expansion lemma_2_4_of_asymptotic_bounds latticeGreen_pos integral_green_gaussian_profile midpoint_error_le tsum_midpoint_error_le iteratedDeriv_two_green_profile green_profile_second_derivative_cell_bound green_profile_midpoint_tail green_profile_tsum_le_integral green_profile_midpoint_tail_rate green_profile_short_integral_rate green_profile_short_sum_rate green_gaussian_sum_expansion LatticeGaussianComparison lemma_2_4_of_lattice_gaussian_comparison LazyLatticeGaussianComparison lazyLatticeGreen_eq lazyLatticeStep_cos lazyLatticeTransition_fourier lazyLatticeTransition_fourier_tilt_factor lazyLatticeCharacteristicComplex_quadratic lazyLatticeCharacteristicComplex_tilt_near lazyLatticeCharacteristicComplex_pow_tilt_error lazyLatticeCharacteristicComplex_uniform_away_zero lazyLatticeCharacteristicComplex_integral_near_error lattice_gaussian_fourier_integral_tilted lazyLatticeTransition_gaussian_tilt_error lazyLatticeTransition_gaussian_intermediate lazyLatticeCharacteristic_quadratic lazyLatticeCharacteristic_le_exp lazyLatticeCharacteristic_uniform_away_zero lazyLatticeCharacteristic_pow_gaussian_error lattice_gaussian_fourier_integral lazyLatticeCharacteristic_integral_near_error lazyLatticeCharacteristic_integral_far_bound lazyLatticeTransition_gaussian_error lazyLatticeTransition_gaussian_error_rate green_intermediate_error_tsum_le lazyLatticeTransition_le_exp_distance lazyLatticeTransition_short_sum abs_lazyLatticeCharacteristic_lt_one lemma_2_4_of_lazy_lattice_gaussian_comparison', 4,
     'Lawler, Theorem 1.5.4. Lean derives the off-diagonal bounds from the Green expansion by absorbing the finitely many short displacements into the constants.'),
    ('exitZ', 'checked', 'Lemma 2.5', 'Lattice exit identity', '', 'lemma_2_5 Lemma25 killedGreen atExit', 4,
     'Split the lattice Green function at the first exit from the inner box.'),
    ('exitT', 'checked', 'Lemma 2.6', 'Torus exit identity', '', 'lemma_2_6 torusHeatRelaxation heatKernel_semigroup Lemma26 lemma_2_6_of_relaxation TorusHeatRelaxation heatKernel_uniform_minorization heatKernel_contract lemma_2_6_of_poisson_equation TorusGreenEquation hasDerivAt_heatKernel occupation summable_torus_exit first_exit_of_poisson_equation summable_occupation_one_of_drift', 5,
     'The zero-average kernel contributes a correction equal to the mean exit time divided by the volume.'),
    ('torus', 'checked', 'Lemma 2.7', 'Torus decay', '', 'lemma_2_7 Lemma27 torusDistance torusGreen_near_far torus_partial_sum_near_far card_liftIndexBox_le torusDistance_le_translatedLift torusGreen_le_truncated_occupation lattice_transition_far_before_cutoff torus_heatKernel_short_integral poissonJumpWeight_tail_le integral_poissonJumpWeight torus_heatKernel_long_integral torus_heatKernel_centered_le_exp torusStepEigenvalue_gap torus_heatKernel_fourier torus_transition_partial_sum_eq_sum_lifts torus_transition_eq_sum_lifts lattice_transition_eq_zero_of_coord', 5,
     'The short-time torus occupation sum is periodized over lattice lifts. The spectral estimate bounds the long-time tail. The spectral tail and the Poisson cutoff reduce the integral to near and far lattice lifts. Substituting the cutoffs gives the stated decay and exponential remainder.'),
    ('diagonal', 'checked', 'Equations (15)–(17)', 'Diagonal variance rate', 'decay exitZ exitT torus',
     'DiagonalRate diagonalRate_of_green diagonal_comparison lattice_boundary_dist torus_boundary_dist killedGreen_inner_lift torus_inner_exit_le abs_atExit_le lattice_inner_boundary_coordinate', 9,
     'Compare the killed walks in the inner box, use translation invariance, and bound the mean exit time by a constant times n². Lean checks the killed-walk comparison and the quadratic exit-time bound. Both Green-function bounds are available.'),
    ('rate', 'checked', 'Equation (18)', 'Error at the threshold', 'diagonal',
     'varianceAtThreshold_of_diagonalRate VarianceAtThreshold threshold', 10,
     'The error in the diagonal variance times the squared threshold tends to zero.'),
    ('couple', 'checked', 'Lemma 2.8', 'Field coupling', 'exitZ exitT diagonal', 'Lemma28 CouplingBound interior torus_residualKernel_eq_killedGreen lattice_residualKernel_eq_killedGreen residualField_isGaussianProcess residualField_moments residualField_isGFF finite_isGFF_unique exists_innerBox_residual_laws_eq exists_innerBox_residual_coupling boundaryAverage_gaussian_variance boundary_variance_near_far innerBox_exitWeight_le_halfSpace exitWeight_inner_lift exitWeight_halfSpace_images exitWeight_halfSpace_decay lattice_inner_exitWeight_decay torus_inner_exitWeight_decay interior_lattice_boundary_distance lattice_boundary_near_pairs_card torus_boundary_near_pairs_card lattice_boundary_variance_of_green torus_boundary_variance_of_green innerBox_coupling_tail lemma_2_8_of_boundary_variance lattice_boundary_variance_rate torus_boundary_variance_rate lemma_2_8', 5,
     'Abächerli couples the residual Gaussian fields using their common killed Green kernel. Lean proves that the residual laws on the inner box agree by computing their common covariance and applying finite Gaussian uniqueness. Lean constructs the joint law with equal residuals and expands the variance of the harmonic averages. Lean derives the exponential coupling estimate from polynomial boundary variance bounds and reduces those bounds to exit weights, boundary pair counts, and Green estimates. Lean checks the half-space comparison, transfer of exit weights, the method-of-images formula, and the quantitative decay of lattice and torus exit weights, and the near-pair counts. The balanced cutoff gives both polynomial variance bounds and completes the exponential estimate. The estimate is a hypothesis of Lemma 4.1. The existence of the coupling is used in Lemma 3.1.'),
    ('boundary', 'checked', 'Section 4.1', 'Boundary events A, B', 'rate',
     'boundaryEstimate BoundaryEstimate eventA eventB', 10,
     'Apply Gaussian tail bounds and a union bound to the sites outside the interior. Only the torus estimate needs (18).'),
    ('bulk', 'checked', 'Section 4.1', 'Interior event C', 'couple',
     'interiorEstimate InteriorEstimate eventC', 11,
     'Use the inequality in Lemma 2.8 at the scaled tolerance and control the normalization.'),
    ('events', 'checked', 'Lemma 4.1', 'Good events', 'boundary bulk',
     'lemma_4_1_of_diagonal Lemma41 lemma_4_1 GoodEvents', 7,
     'Lean combines the three probability estimates conditional on the threshold error and the two estimates.'),
    ('cch', 'checked', 'Equation (5)', 'Lattice Poisson limit', '',
     'Equation5 BoxLimit zeta gaussian_integral_mills gaussianReal_mills lattice_site_mills lattice_threshold_exponent lattice_site_exceedance_limit lattice_site_interval_limit lattice_rectangle_firstMoment_limit cubeRectangle_grid_density lattice_box_firstMoment lattice_steinChen_b1_tendsto_zero latticeGreen_offdiag_gap lattice_pair_exceedance_polynomial lattice_steinChen_b2_tendsto_zero distantResidual_indep lattice_condExp_distant distantResidual_law distantAverage_tail latticeDependence_conditionalMean_variance gaussianTail_perturbed_limit lattice_conditional_exceedance_good_bound lattice_conditional_large_shift_bound lattice_conditional_exceedance_error_tendsto_zero integral_condExp_error_le_of_le lattice_conditional_interval_error_tendsto_zero poissonVoidStein_equation steinChen_event_void_bound steinChen_event_void_limit lattice_steinChen_void_limit lattice_height_interval_conditional_error lattice_joint_rectangle_void_limit occupancy_pattern_limit eventual_collision_bound occupancy_laplace_limit lattice_partition_laplace_bound poisson_partition_product_error lattice_partition_poisson_error partition_sum_sq_le integral_laplace_error_le lattice_laplace_of_partition_approximations rectangleMeshCell_disjoint iUnion_rectangleMeshCell rectangleMesh_total_intensity rectangleMesh_cell_intensity_le exists_rectangleMesh_small_oscillation lattice_laplace_functional_limit box_weak_of_laplace lattice_box_limit_of_poisson_laplace finitePoissonProcess_laplace_intensity assembleSlabSamples_measurable boxPoissonLaw boxIntensity_eq_sum_slabs boxPoissonLaw_laplace lattice_tendsto_boxPoissonLaw slabSample_count_laplace slabSamples_prefix_count_laplace boxPoissonLaw_count_moments probability_eq_of_cube_moments boxPoissonLaw_isPoisson equation5', 5,
     'Chiarini, Cipriani and Hazra (2015). Lean proves the one-site tail and interval limits from the Mills bounds, and proves the first-moment condition for clipped rectangles, including infinite upper height endpoints. The first two Stein–Chen error terms vanish by counting the local neighborhoods and bounding the one-site and two-site exceedance probabilities. For the third term, Lean proves the conditional Gaussian law and the variance estimate for its first-exit shift, and the uniform small-shift exceedance bound. Lean sums the large- and small-shift errors and applies the tower property and endpoint subtraction for finite height intervals. Lean proves the simultaneous void limit for finite disjoint families of clipped rectangles with finite or infinite upper height endpoints. Lean derives finite occupancy laws and a quantitative partition Laplace bound from these limits and the first moments. The partition estimates yield Laplace convergence for compactly supported tests. Lean constructs the Poisson limit on independent height slabs, verifies its count law on disjoint Borel sets, and derives weak convergence in the vague topology. The lattice limit controls high counts in (13) and supplies the limit for Slutsky’s theorem.'),
    ('test', 'checked', 'Equations (6)–(14)', 'Test function comparison', 'events cch',
     'testEstimate TestComparison TestEstimate IsTest', 7,
     'On the good events, use the Lipschitz bound times a high-point count. Apply Portmanteau and send the tolerance to zero.'),
    ('metric', 'checked', 'Sections 3–4', 'Vague metric criterion', '',
     'vagueCriterion exists_vague_family vagueCriterion_of_family metrizesVague_of_approximation exists_slab_cutoff isTest_heightCutoff metrizesVague_of_coordinates nonnegative_tests_inducing box_eval_nonneg_injective VagueCriterion MetrizesVague rho', 5,
     'Lean constructs a countable determining family by uniform approximation on compact slabs and checks the metric and series truncation.'),
    ('compare', 'checked', 'Lemma 3.1', 'Coupled processes are close', 'couple test metric',
     'Lemma31 lemma_3_1 lemma_3_1_of_inputs CloseInProbability lemma31_of_comparison', 6,
     'The checked implication chooses the coupling from Lemma 2.8 and combines Lemma 4.1, (5), the test estimate and the metric criterion.'),
    ('exist', 'checked', 'Section 2', 'Lattice law exists', '', 'lattice_gff_exists latticeGreen_positive lattice_paired_transition_posSemidef latticeExistence_of_positive exists_gaussian_of_finite_covariances LatticeGreenPositive LatticeExistence IsGFF', 3,
     'The lattice Green matrices are positive semidefinite by pairing consecutive transition kernels. Kolmogorov extension then gives the lattice Gaussian law.'),
    ('slutsky', 'checked', 'Section 3', 'Slutsky on the cube', 'compare cch exist',
     'slutskyStep SlutskyStep etaTilde', 6,
     'Apply Slutsky’s theorem to the joint laws, whose sample spaces vary with n.'),
    ('proj', 'checked', 'Section 3', 'Continuous projection', '',
     'project_limit continuous_projectPoints projectPoints_etaTilde projectPoints project', 6,
     'Lean proves continuity of the pushforward, its action on the finite processes, and transfer of weak convergence by continuous mapping.'),
    ('poisson', 'checked', 'Section 3', 'Project the Poisson law', '',
     'projectPoisson measurable_torus_counts projectIntensity ProjectPoisson', 6,
     'The cube intensity pushes forward to the torus intensity. The measurable count events pull back to joint count events on the cube.'),
    ('main', 'checked', 'Theorem 2.2', 'Poisson limit on the torus', 'proj slutsky poisson',
     'Theorem22 theorem_2_2 theorem22_of_equation5 theorem22_of_coupling_and_lattice theorem22_of_remaining_cited_inputs theorem22_of_cited_inputs theorem22_of_lattice_coupling_diagonal theorem22_of_remaining_inputs theorem22_of_comparison eta IsPoisson', 3,
     'Lean derives the convergence statement by combining the lattice limit in equation (5) with comparison and projection.'),
    ('tail', 'checked', 'Section 2.1', 'Upper-tail intensity', '',
     'intensity_upperTail heightIntensity_Ioi upperTail', 3,
     'The spatial factor has mass one and the height integral above z is exp(−z).'),
    ('zero', 'checked', 'Equation (4)', 'Poisson void formula', 'tail',
     'poisson_noExceedance noExceedance', 4,
     'Specializing the Poisson count formula to zero gives the standard Gumbel distribution function.'),
    ('void', 'checked', 'Section 2.1', 'Void-event continuity', '',
     'voidContinuity VoidContinuity', 4,
     'Prove measurability and convergence of void probabilities. The boundary at height z has zero limiting intensity.'),
    ('scale', 'checked', 'Equation (3)', 'Eventually positive scale', '',
     'eventuallyPositiveScale EventuallyPositiveScale scale centering variance', 3,
     'Establish positivity of the lattice variance and eventual positivity of the centering.'),
    ('max', 'checked', 'Equations (2)–(4)', 'Maximum event identity', '',
     'eta_preimage_noExceedance maxAtMost', 4,
     'For any positive scale the preimage of the void event is exactly the event that every field value is at most the threshold.'),
    ('gumbel', 'checked', 'Corollary 2.3', 'Gumbel limit for the maximum', 'zero void main scale max',
     'Corollary23 corollary_2_3 gumbel_of_poisson', 4,
     'Lean derives Corollary 2.3 from Theorem 2.2 alone.'),
]

palette = {
    'input': ('Cited input', '#eef2fb', '#627ca9', '#304b80'),
    'open': ('Open step', '#fff6e3', '#c38b35', '#814e09'),
    'reduction': ('Open result · reduction checked', '#eae6fa', '#775dbc', '#4c348d'),
    'checked': ('Proved step', '#def4ec', '#2e937a', '#12614f'),
}


def declarations():
    result = {}
    for path in sorted((ROOT / 'ZeroAverageGFF').glob('*.lean')):
        lines = path.read_text().splitlines()
        for i, line in enumerate(lines):
            match = re.match(r'^(?:def|theorem|structure|abbrev) (\w+)', line)
            if match:
                j = i + 1
                while j < len(lines) and lines[j].startswith(' '):
                    j += 1
                result[match[1]] = dict(source='\n'.join(lines[i:j]),
                                        location=f'{path.name} · L{i+1}')
    return result


def generate():
    decls = declarations()
    data = {}
    dot = ['digraph proof {',
           '  graph [rankdir=TB bgcolor="#ffffff" pad=0.22 nodesep=0.22 ranksep=0.42 '
           'splines=spline outputorder=edgesfirst fontname="DejaVu Sans"];',
           '  node [shape=box style="rounded,filled" penwidth=1.15 margin="0.14,0.10" '
           'fontname="DejaVu Sans" fontsize=12 fontcolor="#142337"];',
           '  edge [color="#79879a" penwidth=1.2 arrowsize=0.64];']
    legend = ''.join(f'<TD BGCOLOR="{fill}"><FONT COLOR="{ink}">{status}</FONT></TD>'
                     for status, fill, _, ink in palette.values())
    dot.append('  labelloc=b; fontsize=11; label=<<TABLE BORDER="0" CELLBORDER="0" '
               'CELLPADDING="6" CELLSPACING="5"><TR>' + legend + '</TR></TABLE>>;')
    for key, kind, ref, name, needs, sources, page, note in nodes:
        status, fill, line, ink = palette[kind]
        data[key] = dict(name=name, ref=ref, kind=kind, status=status, needs=needs.split(),
                         page=page, note=note, declarations=[decls[k] for k in sources.split()])
        weight = 2.2 if kind == 'reduction' else 1.1
        label = (f'<<FONT COLOR="{ink}" POINT-SIZE="10"><B>{escape(ref)}</B></FONT>'
                 f'<BR/><FONT POINT-SIZE="12">{escape(name)}</FONT>>')
        ordering = 'ordering=in' if key in ('main', 'gumbel') else ''
        dot.append(f'  {key} [{ordering} id="{key}" label={label} fillcolor="{fill}" color="{line}" '
                   f'penwidth={weight} tooltip="{escape(status)}"];')
    graph = {k: v['needs'] for k, v in data.items()}
    order = list(TopologicalSorter(graph).static_order())
    assert set(order) == set(data) and len(nodes) == len(data)
    spine = 'diagonal rate boundary events test compare slutsky main gumbel'.split()
    center = set(zip(spine, spine[1:]))
    for key, deps in graph.items():
        for dep in deps:
            weight = 65 if (dep, key) in center else 1
            dot.append(f'  {dep} -> {key} [id="edge-{dep}-{key}" weight={weight}];')
    dot += ['  {rank=same; decay; exitZ; exitT; torus;}',
            '  {rank=same; rate; couple;}',
            '  {rank=same; events; cch;}',
            '  {rank=same; metric; test;}',
            '  {rank=same; proj; slutsky; poisson;}',
            '  {rank=same; main; tail;}',
            '  {rank=same; scale; max; zero; void;}', '}']
    source = '\n'.join(dot) + '\n'
    svg = subprocess.check_output(['dot', '-Tsvg'], input=source, text=True)
    svg = svg[svg.index('<svg'):]
    html = (ROOT / 'scripts' / 'explorer.html').read_text()
    html = html.replace('<!-- GRAPH -->', svg).replace('/* DATA */', json.dumps(data, ensure_ascii=False))
    DOCS.mkdir(exist_ok=True)
    for ext, text in [('dot', source), ('svg', svg), ('html', html)]:
        (DOCS / f'dependencies.{ext}').write_text(text)
    print(f'{len(data)} nodes, {sum(map(len, graph.values()))} edges. Checked Lean names and acyclicity.')


if __name__ == '__main__':
    generate()
