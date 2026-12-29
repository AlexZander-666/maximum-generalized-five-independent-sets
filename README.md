# Counting maximum generalized 5-independent sets in trees

Bowen Zuo and Xiaojuan Luo · East China University of Science and Technology

[Paper](paper/tree5.pdf) · [LaTeX source](paper/tree5.tex) · [Definitions](lean/Target.lean) · [Theorem](lean/Extremal.lean) · [Additional claims](lean/Report.lean)

For a tree of order n, count the largest vertex sets whose induced components have at most four vertices. Distinct vertex sets are counted separately. Write n = 5p + q with 0 ≤ q ≤ 4. For 1 ≤ n ≤ 4 there is one solution. For p ≥ 1 the sharp maximum over trees is

$$5^{p-1}+\binom{p+3-q}{p}.$$

The construction joins the heads of p disjoint five-vertex paths by a star and adds q leaves at the center. The paper gives one attaining tree for every order. It makes no classification or priority claim.

## Checking the proof

Use Lean 4.33.1 and the commits in [the dependency lock](lean/lake-manifest.json). From a fresh copy, run the following commands with Python 3 and Git available.

```sh
cd lean
lake exe cache get
LEAN_NUM_THREADS=1 python3 -B verify.py
```

With an existing clean dependency cache, use `python3 -B verify.py /path/to/packages` in a fresh lean directory. Each package must be a Git checkout at its locked revision with its compiled dependency files. The script refuses a pre-existing project output directory. It compiles the project one module at a time, rejects warnings, checks the types and transitive axioms listed in [Audit.lean](lean/Audit.lean), and runs leanchecker on every local module. The permitted axioms are propext, Classical.choice and Quot.sound. No external numerical certificate is used.

| Result | Lean declaration | Main steps |
|---|---|---|
| Theorem 1 | Tree298.extremal | Packing, single-block replacement, contraction, two-coordinate injection and attainment |
| Attaining tree for p ≥ 1 | Tree298.witness via Tree298.realizes | Construction, Count and the universal upper bound |
| Residue formulas | Tree298.formulas via Tree298.residues | Binomial identities and divisibility |

The vertices are labeled by Fin n in the main statement. Transport.lean proves invariance under graph isomorphism. The proof counts subsets of a single tree before comparing trees. For small orders it uses a spanning tree of the complete graph. The weighted quotient in Quotient.lean needs only the implication from legal deletion choices to feasible vectors. The converse is proved where it is needed, on the realizing tree.

## Attribution and licensing

Bowen Zuo provided the ideas, decisions and methods. Xiaojuan Luo oversaw the research direction. AI assisted with writing code and preparing the manuscript. The original code in lean/ is licensed under [Apache 2.0](LICENSE). The paper and its LaTeX source are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Third-party dependencies retain their respective licenses and are not distributed here.
