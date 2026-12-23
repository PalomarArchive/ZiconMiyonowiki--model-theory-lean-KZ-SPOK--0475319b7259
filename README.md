# The Schanuel property over the kernel in ultrapowers

A Lean 4 formalization of an ultrapower counterexample to the Schanuel property over the kernel (SPOK), with linear dimension taken over the standard rationals as in [Kirby and Zilber, §§1.2 and 2.2](https://arxiv.org/pdf/1108.1075v2#page=3).

**Start with the [explicit complex example](Solution.lean), the [bound for every tuple length](Solution.lean), or the [verification transcript](Verification.txt).**

## Result

Let $K=\ker(\exp)$, $L=\mathbb Q(K)$ and $B=\operatorname{span}_{\mathbb Q}K$. For a finite tuple $x$, the [predimension](Solution.lean) is

$$
\Delta_F(x)=\operatorname{trdeg}_L L(x,\exp x)
-\dim_{\mathbb Q}\operatorname{span}_{\mathbb Q}\{x_i+B:i<|x|\}.
$$

In a nonprincipal ultrapower of the usual complex exponential field over the natural numbers, take $a=[\log 2]$ and $r=[m\mapsto m]$. For the **same** $a,r$ and every $d\geq 0$, set $x_d=(a,ra,\ldots,r^d a)$. The formalization proves

$$
L(x_d,\exp x_d)=L(a),\qquad
\operatorname{ldim}_{\mathbb Q}(x_d/K)=d+1,\qquad
\Delta_F(x_d)\leq -d.
$$

The pair $(a,ra)$ already violates SPOK. This result is about an ultrapower and leaves Schanuel's conjecture for the original complex exponential field open.

The same estimate holds in any nonprincipal ultrapower over the natural numbers of a characteristic-zero field with a surjective exponential homomorphism and in any ordinarily $\aleph_0$-saturated exponential field of characteristic zero with surjective exponential map. The saturation argument uses one variable over two parameters.

## Proof guide

The declarations in this table are in the `KZ` namespace of [Solution.lean](Solution.lean).

| Mathematical step | Lean declarations |
| --- | --- |
| The partial type and ordinary saturation | [`Witness`](Solution.lean), [`OmegaSaturated`](Solution.lean) |
| Generated field and linear independence modulo the kernel span | [`graph_eq`](Solution.lean), [`independent`](Solution.lean) |
| Dimension bounds for a fixed witness | [`Conclusion`](Solution.lean), [`compute`](Solution.lean) |
| Saturated models | [`saturated_bound`](Solution.lean), [`saturated_not_SPOK`](Solution.lean) |
| Explicit ultrapowers | [`ultrapower_bound`](Solution.lean), [`ultrapower_not_SPOK`](Solution.lean) |
| Elementary equivalence and conditional non-axiomatizability | [`elementary_countermodel`](Solution.lean), [`no_axiomatization`](Solution.lean) |
| Non-uniformity of standard integer character relations | [`no_uniform_formula`](Solution.lean) |
| Standard kernel and the ordinary Schanuel property | [`standard_SC_SPOK`](Solution.lean), [`standard_SC_non_elementary`](Solution.lean) |
| No lower bound on the complex ultrapower | [`complex_deficit`](Solution.lean), [`complex_unbounded`](Solution.lean) |

The non-axiomatizability argument takes an ELA-field satisfying SPOK as input. A standard kernel together with the ordinary Schanuel property suffices. The existence of such a field is an external result of [Bays and Kirby, Theorem 9.1](https://msp.org/ant/2018/12-3/ant-v12-n3-p01-s.pdf#page=41). It is neither assumed as an axiom in the code nor needed for the explicit complex ultrapower example.

## Reproduce the checks

The project pins Lean **4.36.0** and Mathlib [`fc4f59e`](https://github.com/leanprover-community/mathlib4/commit/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). With [elan](https://github.com/leanprover/elan) installed, run these commands from the repository root.

```sh
lake exe cache get
lake build KZ Challenge FirstOrderSPOK
lake env lean -DwarningAsError=true PalomarAudit.lean
lake env lean -DwarningAsError=true FirstOrderAudit.lean
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true Replay.lean
```

- [Audit.lean](Audit.lean) prints definitions, theorem types and the transitive axiom dependencies of 28 declarations. All 28 reports list only `propext`, `Classical.choice` and `Quot.sound`.
- [Replay.lean](Replay.lean) asks Lean's kernel to replay the compiled declarations of `Solution` in the imported environment. This separate driver calls the toolchain's unsafe IO interface. The proof file does not import the driver.
- [Verification.txt](Verification.txt) records a historical clean compilation of the original main-branch proof before the module port with warnings treated as errors, the audit, the kernel replay and SHA-256 hashes of the three Lean files. The recorded run used prebuilt dependencies at the pinned revisions via `LEAN_PATH`. The commands in the transcript are the direct Lean equivalents of the Lake commands above.

## Palomar comparison

[`comparator.json`](comparator.json) selects 24 theorems in one comparison. [`Challenge.lean`](Challenge.lean) states them independently using only Mathlib imports. Its 24 deliberate `sorry` placeholders mark the statements to compare. [`FirstOrderSPOK.lean`](FirstOrderSPOK.lean) publicly imports all 18 original results from [`Solution.lean`](Solution.lean) and proves six further theorems. The original theorem signatures and proofs are unchanged.

[`PalomarAudit.lean`](PalomarAudit.lean) audits the original 18 results. [`FirstOrderAudit.lean`](FirstOrderAudit.lean) audits the six additional theorems and the definition of the diagonal embedding. [`FirstOrderVerification.txt`](FirstOrderVerification.txt) records the local checks. The Apache-2.0 licence covers this repository's code. Cited papers retain their own licences.

## Elementary extensions and first-order theories

- `KZ.diagonal_formula`: every first-order formula, including formulas with parameters, is preserved by the diagonal into the ultrapower.
- `KZ.diagonalElementary`: the diagonal is a Mathlib `Language.ElementaryEmbedding`.
- `KZ.elementary_extension_witness`: for any ELA-field and specified nonzero kernel element t and logarithm a of 2, there is an elementary embedding into an ELA-field in the same Lean universe, and an element r satisfying the full witness conditions over the images of t and a; that extension fails SPOK.
- `KZ.elementary_extension_failure`: every ELA-field embeds elementarily into an ELA-field violating SPOK.
- `KZ.diagonal_theory` and `KZ.no_first_order_theory`: actual Mathlib theory satisfaction is preserved by the diagonal. Given one SPOK ELA-field, no first-order exponential-ring theory axiomatizes SPOK among all ELA-fields in that fixed Lean universe.

The last non-axiomatizability theorem requires an initial SPOK model. The external existence theorem of Bays and Kirby (Theorem 9.1, cited in the metadata) supplies this input at paper level together with the original formal `KZ.standard_SC_SPOK` result; that existence theorem is not formalized here. No existence axiom is added. There is no claim that the complex-field EAC-to-SEAC implication is false.
