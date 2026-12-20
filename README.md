# The Schanuel property over the kernel in ultrapowers

A Lean 4 formalization of an ultrapower counterexample to the Schanuel property over the kernel (SPOK), with linear dimension taken over the standard rationals as in [Kirby and Zilber, §§1.2 and 2.2](https://arxiv.org/pdf/1108.1075v2#page=3).

**Start with the [explicit complex example](KZ.lean#L743), the [bound for every tuple length](KZ.lean#L866), or the [verification transcript](Verification.txt).**

## Result

Let $K=\ker(\exp)$, $L=\mathbb Q(K)$ and $B=\operatorname{span}_{\mathbb Q}K$. For a finite tuple $x$, the [predimension](KZ.lean#L170) is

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

The same estimate holds in any nonprincipal ultrapower over the natural numbers of an ELA-field and in any ordinarily $\aleph_0$-saturated exponential field of characteristic zero with surjective exponential map. The saturation argument uses one variable over two parameters.

## Proof guide

All declarations below are in the `KZ` namespace of [KZ.lean](KZ.lean).

| Mathematical step | Lean declarations |
| --- | --- |
| The partial type and ordinary saturation | [`Witness`](KZ.lean#L111), [`OmegaSaturated`](KZ.lean#L319) |
| Generated field and linear independence modulo the kernel span | [`graph_eq`](KZ.lean#L186), [`independent`](KZ.lean#L226) |
| Dimension bounds for a fixed witness | [`Conclusion`](KZ.lean#L253), [`compute`](KZ.lean#L258) |
| Saturated models | [`saturated_bound`](KZ.lean#L425), [`saturated_not_SPOK`](KZ.lean#L429) |
| Explicit ultrapowers | [`ultrapower_bound`](KZ.lean#L569), [`ultrapower_not_SPOK`](KZ.lean#L574) |
| Elementary equivalence and conditional non-axiomatizability | [`elementary_countermodel`](KZ.lean#L643), [`no_axiomatization`](KZ.lean#L653) |
| Non-uniformity of standard integer character relations | [`no_uniform_formula`](KZ.lean#L698) |
| Standard kernel and the ordinary Schanuel property | [`standard_SC_SPOK`](KZ.lean#L796), [`standard_SC_non_elementary`](KZ.lean#L844) |
| No lower bound on the complex ultrapower | [`complex_deficit`](KZ.lean#L866), [`complex_unbounded`](KZ.lean#L872) |

The non-axiomatizability argument takes an ELA-field satisfying SPOK as input. A standard kernel together with the ordinary Schanuel property suffices. The existence of such a field is an external result of [Bays and Kirby, Theorem 9.1](https://msp.org/ant/2018/12-3/ant-v12-n3-p01-s.pdf#page=41). It is neither assumed as an axiom in the code nor needed for the explicit complex ultrapower example.

## Reproduce the checks

The project pins Lean **4.36.0** and Mathlib [`fc4f59e`](https://github.com/leanprover-community/mathlib4/commit/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). With [elan](https://github.com/leanprover/elan) installed, run these commands from the repository root.

```sh
lake exe cache get
lake build KZ
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true Replay.lean
```

- [Audit.lean](Audit.lean) prints definitions, theorem types and the transitive axiom dependencies of 28 declarations. All 28 reports list only `propext`, `Classical.choice` and `Quot.sound`.
- [Replay.lean](Replay.lean) asks Lean's kernel to replay the compiled declarations of `KZ` in the imported environment. This separate driver calls the toolchain's unsafe IO interface. The proof file does not import the driver.
- [Verification.txt](Verification.txt) records a clean compilation with warnings treated as errors, the audit, the kernel replay and SHA-256 hashes of the three Lean files. The recorded run used prebuilt dependencies at the pinned revisions via `LEAN_PATH`. The commands in the transcript are the direct Lean equivalents of the Lake commands above.
