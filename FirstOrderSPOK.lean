module
public import Solution
public import Mathlib.ModelTheory.ElementaryMaps

@[expose] public section

/-! ## Actual elementary embeddings for the SPOK counterexample

This supplement uses Mathlib's first-order syntax, semantics, elementary embeddings
and theory satisfaction. It does not replace the original comparison statements. -/
noncomputable section

open FirstOrder FirstOrder.Language Filter
open scoped FirstOrder

namespace KZ
universe u v
attribute [local instance] upField upChar
variable {F : Type u} [Field F] [CharZero F]

/-- Realization with the canonical exponential-ring structure. -/
def FORealize (E : ExpMap F) {α : Type v} (φ : Lang.Formula α) (x : α → F) : Prop :=
  letI := model E
  φ.Realize x

omit [CharZero F] in
/-- The diagonal preserves all formulas, including formulas with parameters. -/
theorem diagonal_formula (U : Ultrafilter ℕ) (E : ExpMap F) {α : Type v}
    (φ : Lang.Formula α) (x : α → F) :
    FORealize (liftExp U E) φ (fun i => (↑(x i) : Up U F)) ↔ FORealize E φ x := by
  unfold FORealize
  rw [model_eq U E]
  let _ := model E
  exact (Ultraproduct.realize_formula_cast (M := fun _ => F) (u := U) φ
    (fun i _ => x i)).trans eventually_const

/-- The usual diagonal map is a Mathlib elementary embedding, rather than just
an agreement on sentences. -/
abbrev ExpElementaryEmbedding {K : Type u} [Field K] [CharZero K]
    (E : ExpMap F) (D : ExpMap K) :=
  @Language.ElementaryEmbedding Lang F K (model E) (model D)

def diagonalElementary (U : Ultrafilter ℕ) (E : ExpMap F) :
    ExpElementaryEmbedding E (liftExp U E) := by
  letI := model E
  letI := model (liftExp U E)
  exact { toFun := fun x => ↑x
          map_formula' := fun _ φ x => diagonal_formula U E φ x }

/-- Apply the elementary embedding with both structures explicitly supplied. -/
def eApply {K : Type u} [Field K] [CharZero K] (E : ExpMap F) (D : ExpMap K)
    (e : ExpElementaryEmbedding E D) (x : F) : K :=
  @Language.ElementaryEmbedding.toFun Lang F K (model E) (model D) e x

@[simp] theorem diagonal_apply (U : Ultrafilter ℕ) (E : ExpMap F) (x : F) :
    eApply E (liftExp U E) (diagonalElementary U E) x = (↑x : Up U F) := rfl

/-- An elementary extension with all of the original witness parameters fixed
by their canonical images. This proves the local compactness obstruction using
an explicit ultrapower realization of the finitely satisfiable type. -/
theorem elementary_extension_witness (E : ExpMap F) [IsAlgClosed F]
    {t a : F} (tn : t ≠ 0) (ht : E.exp t = 1) (ha : E.exp a = 2) :
    ∃ (K : Type u) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K)
      (D : ExpMap K) (e : ExpElementaryEmbedding E D) (r : K),
      Witness D (eApply E D e t) (eApply E D e a) r ∧ ¬ SPOK D := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hu : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let e := diagonalElementary U E
  refine ⟨Up U F, upField U, upChar U, up_closed U, liftExp U E, e,
    index U F, ?_, ultrapower_not_SPOK U E hu⟩
  exact lift_witness U E hu tn ht ha

/-- The existential extension statement itself requires no SPOK premise. -/
theorem elementary_extension_failure (E : ExpMap F) [IsAlgClosed F] :
    ∃ (K : Type u) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K)
      (D : ExpMap K), Nonempty (ExpElementaryEmbedding E D) ∧ ¬ SPOK D := by
  obtain ⟨t,a,tn,ht,ha⟩ := choose_params E
  obtain ⟨K,hf,hc,hac,D,e,r,hw,hn⟩ := elementary_extension_witness E tn ht ha
  exact ⟨K,hf,hc,hac,D,⟨e⟩,hn⟩

/-- Mathlib theory satisfaction, not an abstract transfer predicate. -/
def FOTheoryModels (E : ExpMap F) (T : Lang.Theory) : Prop :=
  letI := model E
  F ⊨ T

theorem diagonal_theory (U : Ultrafilter ℕ) (E : ExpMap F) (T : Lang.Theory) :
    FOTheoryModels (liftExp U E) T ↔ FOTheoryModels E T := by
  let _ := model E
  let _ := model (liftExp U E)
  exact ((diagonalElementary U E).theory_model_iff T).symm

/-- If the printed SPOK class is nonempty among ELA-fields in universe u,
no first-order exponential-ring theory axiomatizes it. -/
theorem no_first_order_theory (E : ExpMap F) [IsAlgClosed F] (hE : SPOK E) :
    ¬ ∃ T : Lang.Theory,
      ∀ (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (D : ExpMap K),
        SPOK D ↔ FOTheoryModels D T := by
  rintro ⟨T,hT⟩
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hu : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let _ : IsAlgClosed (Up U F) := up_closed U
  have hM : FOTheoryModels E T := (hT F E).mp hE
  have hUp : FOTheoryModels (liftExp U E) T := (diagonal_theory U E T).mpr hM
  exact ultrapower_not_SPOK U E hu ((hT (Up U F) (liftExp U E)).mpr hUp)

end KZ
end

#print axioms KZ.diagonal_formula
#print axioms KZ.diagonalElementary
#print axioms KZ.diagonal_apply
#print axioms KZ.elementary_extension_witness
#print axioms KZ.elementary_extension_failure
#print axioms KZ.diagonal_theory
#print axioms KZ.no_first_order_theory

#check KZ.elementary_extension_witness
#check KZ.no_first_order_theory
