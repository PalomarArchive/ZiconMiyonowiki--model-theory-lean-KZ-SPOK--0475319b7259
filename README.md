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

The same estimate holds in any nonprincipal ultrapower over the natural numbers of an ELA-field and in any ordinarily $\aleph_0$-saturated exponential field of characteristic zero with surjective exponential map. The saturation argument uses one variable over two parameters.

## Proof guide

All declarations below are in the `KZ` namespace of [Solution.lean](Solution.lean).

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
lake build KZ
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true Replay.lean
```

- [Audit.lean](Audit.lean) prints definitions, theorem types and the transitive axiom dependencies of 28 declarations. All 28 reports list only `propext`, `Classical.choice` and `Quot.sound`.
- [Replay.lean](Replay.lean) asks Lean's kernel to replay the compiled declarations of `KZ` in the imported environment. This separate driver calls the toolchain's unsafe IO interface. The proof file does not import the driver.
- [Verification.txt](Verification.txt) records a clean compilation with warnings treated as errors, the audit, the kernel replay and SHA-256 hashes of the three Lean files. The recorded run used prebuilt dependencies at the pinned revisions via `LEAN_PATH`. The commands in the transcript are the direct Lean equivalents of the Lake commands above.


## Palomar snapshot

The `main` branch is unchanged. This branch contains an independent public mathematical statement in `Challenge.lean`, the complete original proof (ported to Lean modules) in `Solution.lean`, and a compatibility import in `KZ.lean`. The deliberate `sorry` entries in the Challenge are the statements to be compared, not holes in the proof. All 18 compared declarations compiled locally and their axiom audit returned only `propext`, `Classical.choice`, and `Quot.sound`. The independent Palomar verification is not yet claimed. `Verification.txt` is the historical verification of the original main-branch proof, before the module port. `PalomarAudit.lean` reproduces the new axiom audit. The Apache-2.0 license covers this code repository snapshot and does not license any cited paper.
