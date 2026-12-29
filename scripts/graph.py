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
    ('decay', 'input', 'Lemma 2.4', 'Lattice decay', '', 'Lemma24', 4,
     'Lawler, Theorem 1.5.4. The boundary argument uses the upper bound away from the diagonal.'),
    ('exitZ', 'input', 'Lemma 2.5', 'Lattice exit identity', '', 'Lemma25 killedGreen atExit', 4,
     'Split the lattice Green function at the first exit from the inner box.'),
    ('exitT', 'input', 'Lemma 2.6', 'Torus exit identity', '', 'Lemma26 occupation', 5,
     'The zero-average kernel contributes a correction equal to the mean exit time divided by the volume.'),
    ('torus', 'input', 'Lemma 2.7', 'Torus decay', '', 'Lemma27 torusDistance', 5,
     'Use the off-diagonal graph-distance estimate at the boundary of the projected box.'),
    ('diagonal', 'open', 'Equations (15)–(17)', 'Diagonal variance rate', 'decay exitZ exitT torus',
     'DiagonalRate varianceError', 9,
     'Compare the killed walks in the inner box, use translation invariance, and bound the mean exit time by a constant times n². The comparison and exit-time bound still need proofs.'),
    ('rate', 'open', 'Equation (18)', 'Error at the threshold', 'diagonal',
     'VarianceAtThreshold threshold', 10,
     'The error in the diagonal variance times the squared threshold tends to zero.'),
    ('couple', 'input', 'Lemma 2.8', 'Field coupling', '', 'Lemma28 CouplingBound interior', 5,
     'Abächerli supplies joint laws and a uniform exponential estimate on the interior. The estimate is a hypothesis of Lemma 4.1. The existence of the coupling is used in Lemma 3.1.'),
    ('boundary', 'open', 'Section 4.1', 'Boundary events A, B', 'rate',
     'BoundaryEstimate eventA eventB', 10,
     'Apply Gaussian tail bounds and a union bound to the sites outside the interior. Only the torus estimate needs (18).'),
    ('bulk', 'open', 'Section 4.1', 'Interior event C', 'couple',
     'InteriorEstimate eventC', 11,
     'Use the inequality in Lemma 2.8 at the scaled tolerance and control the normalization.'),
    ('events', 'reduction', 'Lemma 4.1', 'Good events', 'boundary bulk',
     'Lemma41 GoodEvents lemma41_of_estimates', 7,
     'Lean combines the three probability estimates conditional on the threshold error and the two estimates.'),
    ('cch', 'input', 'Equation (5)', 'Lattice Poisson limit', '',
     'Equation5 BoxLimit zeta', 5,
     'Chiarini, Cipriani and Hazra (2015). The lattice limit controls high counts in (13) and supplies the limit for Slutsky’s theorem.'),
    ('test', 'open', 'Equations (6)–(14)', 'Test function comparison', 'events cch',
     'TestComparison TestEstimate IsTest', 7,
     'On the good events, use the Lipschitz bound times a high-point count. Apply Portmanteau and send the tolerance to zero.'),
    ('metric', 'open', 'Sections 3–4', 'Vague metric criterion', '',
     'VagueCriterion MetrizesVague rho', 5,
     'Construct a countable determining family as in Resnick. Truncate the metric series to pass from individual tests to convergence in probability.'),
    ('compare', 'reduction', 'Lemma 3.1', 'Coupled processes are close', 'couple test metric',
     'Lemma31 CloseInProbability lemma31_of_comparison', 6,
     'The checked implication chooses the coupling from Lemma 2.8 and combines Lemma 4.1, (5), the test estimate and the metric criterion.'),
    ('exist', 'open', 'Section 2', 'Lattice law exists', '', 'LatticeExistence IsGFF', 3,
     'The torus theorem quantifies over torus laws. To invoke the lattice theorem one must supply an infinite-volume Gaussian law.'),
    ('slutsky', 'open', 'Section 3', 'Slutsky on the cube', 'compare cch exist',
     'SlutskyStep etaTilde', 6,
     'Apply Slutsky’s theorem to the joint laws, whose sample spaces vary with n.'),
    ('proj', 'checked', 'Section 3', 'Continuous projection', '',
     'project_limit continuous_projectPoints projectPoints_etaTilde projectPoints project', 6,
     'Lean proves continuity of the pushforward, its action on the finite processes, and transfer of weak convergence by continuous mapping.'),
    ('poisson', 'open', 'Section 3', 'Project the Poisson law', '',
     'ProjectPoisson boxIntensity intensity', 6,
     'Identify the projected intensity and verify the joint count law under projection.'),
    ('main', 'reduction', 'Theorem 2.2', 'Poisson limit on the torus', 'proj slutsky poisson',
     'Theorem22 theorem22_of_comparison eta IsPoisson', 3,
     'The main convergence statement remains open. Lean checks the reduction from the lattice law, (5), Lemma 3.1, Slutsky and the projected Poisson law.'),
    ('tail', 'checked', 'Section 2.1', 'Upper-tail intensity', '',
     'intensity_upperTail heightIntensity_Ioi upperTail', 3,
     'The spatial factor has mass one and the height integral above z is exp(−z).'),
    ('zero', 'checked', 'Equation (4)', 'Poisson void formula', 'tail',
     'poisson_noExceedance noExceedance', 4,
     'Specializing the Poisson count formula to zero gives the standard Gumbel distribution function.'),
    ('void', 'open', 'Section 2.1', 'Void-event continuity', '',
     'VoidContinuity', 4,
     'Prove measurability and convergence of void probabilities. The boundary at height z has zero limiting intensity.'),
    ('scale', 'open', 'Equation (3)', 'Eventually positive scale', '',
     'EventuallyPositiveScale scale centering variance', 3,
     'Establish positivity of the lattice variance and eventual positivity of the centering.'),
    ('max', 'checked', 'Equations (2)–(4)', 'Maximum event identity', '',
     'eta_preimage_noExceedance maxAtMost', 4,
     'For any positive scale the preimage of the void event is exactly the event that every field value is at most the threshold.'),
    ('gumbel', 'reduction', 'Corollary 2.3', 'Gumbel limit for the maximum', 'zero void main scale max',
     'Corollary23 corollary23_of_theorem22', 4,
     'The conclusion remains open. Lean checks the implication from Theorem 2.2, eventual positivity of the scale and the continuity-set step.'),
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
