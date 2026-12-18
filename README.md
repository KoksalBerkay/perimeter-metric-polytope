# Volume of the perimeter-bounded metric polytope

**Köksal Berkay Denktaş** · [ORCID 0009-0008-9261-1007](https://orcid.org/0009-0008-9261-1007) · [Zenodo DOI 10.5281/zenodo.25372622](https://doi.org/10.5281/zenodo.25372622) · [GitHub](https://github.com/KoksalBerkay/perimeter-metric-polytope)

The paper concerns symmetric arrays of pairwise distances in the unit cube
satisfying the three triangle inequalities and the additional perimeter
constraint $x_{ij} + x_{ik} + x_{jk} \le 2$ on each triple. This is the
**perimeter-bounded** metric polytope $\mathrm{MET}_n$, not the diameter-only
metric body or the cut polytope.

Writing $N_n = \binom{n}{2}$, the logarithm of its volume is
$-N_n \log 3 + \Theta(n^{3/2})$. In particular, the $N_n$-th root of the volume
tends to $1/3$. The paper gives a lower bound of $2/9$ for the $\liminf$ of the
normalized $n^{3/2}$ correction; it does not claim that $2/9$ is its exact
coefficient. For integer distances in $\{0, \dots, Q\}$ with perimeter at most
$2Q$, the number of feasible labelings has $N_n$-th root tending to
$\lfloor Q/3 \rfloor + 1$ for every fixed $Q \ge 0$.

## Read and reproduce

- **Paper:** [paper/Denktas - Volume of the perimeter-bounded metric polytope.pdf](paper/Denktas%20-%20Volume%20of%20the%20perimeter-bounded%20metric%20polytope.pdf);
  editable AMS-LaTeX source and bibliography in [paper/paper.tex](paper/paper.tex)
  and [paper/references.bib](paper/references.bib).
- **Lean 4:** [lean/PerimeterMetric.lean](lean/PerimeterMetric.lean) (Lean 4.36.0,
  `Init` only; axiom audit recorded in [AXIOMS.txt](AXIOMS.txt)): kernel-checked
  four-corner criterion; unique maximum box within one triangle; point-label and
  full-cell palette bounds within one triangle; exact corner-pattern
  identification and disjointness; the algebra behind the $2/9$ lower
  coefficient and the inverse-square recurrence. The complete-graph, measure,
  probabilistic, entropy, and asymptotic results are paper proofs, not Lean
  theorems. All 18 audits use only standard Lean axioms, with no `sorry`s.
- **Independent finite checks:** [tests/check_palettes.py](tests/check_palettes.py),
  independent exact finite checks (not formal proofs).

With Lean 4.36.0 on `PATH` (or set `LEAN=/path/to/lean`) and Python 3:

    ./check.sh

To rebuild the PDF from `paper/` with TeX Live (AMS, Latin Modern, `geometry`,
`microtype`, `hyperref`) or Tectonic:

    cd paper && pdflatex paper.tex && bibtex paper && pdflatex paper.tex && pdflatex paper.tex

## Historical references

- [Aaron Roth's 2011 question](https://mathoverflow.net/questions/52661/estimating-the-volume-of-the-metric-polytope)
  explicitly asks for estimates in the perimeter model.
- [Kozma, Meyerovitch, Peled and Samotij](https://arxiv.org/abs/2104.01689)
  study the diameter-only model and supply the general entropy tool used
  for the upper bound.
- [Avis, Devroye and Deza](https://arxiv.org/abs/2604.16735)
  formulate the perimeter-model exponential-rate question explicitly.
