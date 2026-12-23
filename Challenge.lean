module
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.ModelTheory.Ultraproducts
public import Mathlib.ModelTheory.ElementaryMaps
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.RingTheory.Adjoin.Polynomial.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.FinTrdeg
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

@[expose] public section
/-! The exponential map, its kernel and the finitely satisfiable requirements. -/
noncomputable section
open Polynomial Filter
namespace KZ
universe u
variable {F : Type u} [Field F] [CharZero F]

/-- These are all the exponential field axioms we use. -/
structure ExpMap (F : Type u) [Field F] where
  exp : F → F
  zero : exp 0 = 1
  add : ∀ x y, exp (x + y) = exp x * exp y
  onto : ∀ y, y ≠ 0 → ∃ x, exp x = y

variable (E : ExpMap F)

def ker : Set F := {x | E.exp x = 1}
def base : IntermediateField ℚ F := IntermediateField.adjoin ℚ (ker E)
def space : Submodule ℚ F := Submodule.span ℚ (ker E)

inductive Test where
  | ratio
  | power (j : ℕ)
  | avoid (p : ℤ[X]) (hp : p ≠ 0)

def value (p : ℤ[X]) (r : F) : F := p.eval₂ (Int.castRingHom F) r

def Holds (t a r : F) : Test → Prop
  | .ratio => E.exp (t*r) = 1
  | .power j => E.exp (t * E.exp (r^j * a)) = 1
  | .avoid p _ => E.exp (value p r * a) ≠ 1

def Witness (t a r : F) : Prop :=
  t ≠ 0 ∧ E.exp t = 1 ∧ E.exp a = 2 ∧ ∀ i, Holds E t a r i


end KZ
end

/-! The two dimensions are computed in different ambient objects. -/
noncomputable section
open Polynomial
open scoped IntermediateField.algebraAdjoinAdjoin
namespace KZ
universe u
variable {F : Type u} [Field F] [CharZero F]

variable (E : ExpMap F)
def tuple (a r : F) (d : ℕ) (i : Fin (d+1)) : F := r ^ (i : ℕ) * a

def graphField {n : ℕ} (x : Fin n → F) : IntermediateField (base E) F :=
  IntermediateField.adjoin (base E) (Set.range x ∪ Set.range (E.exp ∘ x))

def td {n : ℕ} (x : Fin n → F) : Cardinal.{u} :=
  Algebra.trdeg (base E) (graphField E x)

def ld {n : ℕ} (x : Fin n → F) : ℕ :=
  Module.finrank ℚ (Submodule.span ℚ (Set.range (fun i => (space E).mkQ (x i))))

def delta {n : ℕ} (x : Fin n → F) : ℤ := (td E x).toNat - (ld E x : ℤ)

def SPOK : Prop := ∀ (n : ℕ) (x : Fin n → F), 0 ≤ delta E x

/-- A single witness controls every initial segment, including the binary one. -/
def Conclusion (a r : F) : Prop :=
  E.exp a = 2 ∧ r ∈ base E ∧ ∀ d : ℕ,
    td E (tuple a r d) ≤ 1 ∧ ld E (tuple a r d) = d+1 ∧
    delta E (tuple a r d) ≤ -(d : ℤ)


lemma graph_eq {t a r : F} (h : Witness E t a r) (d : ℕ) :
    graphField E (tuple a r d) = IntermediateField.adjoin (base E) {a}
  := by sorry

theorem compute {t a r : F} (h : Witness E t a r) : Conclusion E a r
  := by sorry

end KZ
end

/-! Actual first-order terms and formulas in the exponential ring language. -/
noncomputable section
open FirstOrder FirstOrder.Language Polynomial Filter
namespace KZ
universe u
variable {F : Type u} [Field F]

inductive Sym : ℕ → Type
  | zero : Sym 0
  | one : Sym 0
  | neg : Sym 1
  | exp : Sym 1
  | add : Sym 2
  | mul : Sym 2

abbrev Lang : Language := ⟨Sym, fun _ => Empty⟩
def interp (E : ExpMap F) : {n : ℕ} → Sym n → (Fin n → F) → F
  | _, .zero, _ => 0
  | _, .one, _ => 1
  | _, .neg, v => -v 0
  | _, .exp, v => E.exp (v 0)
  | _, .add, v => v 0 + v 1
  | _, .mul, v => v 0 * v 1

@[instance_reducible] def model (E : ExpMap F) : Lang.Structure F where
  funMap := @interp F _ E
  RelMap := fun {_} e => nomatch e

variable (E : ExpMap F)

def SatAt {α : Type} (b : α → F) (r : F) (φ : Lang.Formula (Option α)) : Prop :=
  letI := model E
  φ.Realize (fun o => o.elim r b)

/-- Finite parameter tuples, arbitrary finitely satisfiable families of one-variable
formulas with those parameters. There is no restriction on extensions of the kernel. -/
def OmegaSaturated : Prop :=
  ∀ {α : Type} [Fintype α] (b : α → F) {ι : Type} (p : ι → Lang.Formula (Option α)),
    (∀ s : Finset ι, ∃ r : F, ∀ i ∈ s, SatAt E b r (p i)) →
    ∃ r : F, ∀ i, SatAt E b r (p i)

def pars (t a : F) (b : Bool) := if b then a else t

variable [CharZero F]

theorem saturated_bound (hs : OmegaSaturated E) : ∃ a r, Conclusion E a r
  := by sorry

theorem saturated_not_SPOK (hs : OmegaSaturated E) : ¬ SPOK E
  := by sorry

end KZ
end

/-! A concrete ultrapower, with the field operations and first-order interpretation
checked against mathlib's version of Łoś's theorem. -/
noncomputable section
open FirstOrder FirstOrder.Language Polynomial Filter
namespace KZ
universe u
variable {F : Type u} [Field F] (U : Ultrafilter ℕ)

abbrev Up (U : Ultrafilter ℕ) (F : Type u) := Germ (U : Filter ℕ) F

lemma large_ne {f : ℕ → F} (h : (↑f : Up U F) ≠ 0) : ∀ᶠ m in U, f m ≠ 0 := by
  apply Ultrafilter.eventually_not.mpr
  intro he
  exact h ((Germ.coe_eq (g := fun _ => 0)).mpr he)

@[implicit_reducible] def upField : Field (Up U F) := by
  apply IsField.toField
  refine ⟨exists_pair_ne _, mul_comm, ?_⟩
  intro x
  induction x using Germ.inductionOn with
  | h f =>
    intro hn
    refine ⟨↑(fun m => (f m)⁻¹), ?_⟩
    exact (Germ.coe_eq (f := fun m => f m * (f m)⁻¹) (g := fun _ => 1)).mpr
      ((large_ne U hn).mono fun _ hm => mul_inv_cancel₀ hm)

attribute [local instance] upField

theorem upChar [CharZero F] : CharZero (Up U F) where
  cast_injective m n h := by
    have he : (m : F) = (n : F) := (Germ.const_inj (l := (U : Filter ℕ))).mp h
    exact Nat.cast_injective he

attribute [local instance] upChar

variable (E : ExpMap F)

def liftExp : ExpMap (Up U F) where
  exp := Germ.map E.exp
  zero := (Germ.coe_eq (f := fun _ => E.exp 0) (g := fun _ => 1)).mpr
    (Eventually.of_forall fun _ => E.zero)
  add := by
    intro x y
    induction x using Germ.inductionOn with
    | h f =>
      induction y using Germ.inductionOn with
      | h g =>
        exact (Germ.coe_eq (f := fun m => E.exp (f m + g m))
          (g := fun m => E.exp (f m) * E.exp (g m))).mpr (Eventually.of_forall fun _ => E.add _ _)
  onto := by
    intro y
    induction y using Germ.inductionOn with
    | h g =>
      intro hn
      have ex (m : ℕ) : ∃ x, g m ≠ 0 → E.exp x = g m := by
        by_cases h : g m = 0
        · exact ⟨0, fun hm => (hm h).elim⟩
        · obtain ⟨x,hx⟩ := E.onto _ h
          exact ⟨x, fun _ => hx⟩
      choose f hf using ex
      exact ⟨↑f, (Germ.coe_eq (f := fun m => E.exp (f m)) (g := g)).mpr
        ((large_ne U hn).mono hf)⟩

@[instance_reducible] def ultramodel : Lang.Structure (Up U F) :=
  letI : Lang.Structure F := model E
  Ultraproduct.«structure» (L := Lang) (M := fun _ => F) (u := U)

def Models (φ : Lang.Sentence) : Prop :=
  letI := model E
  F ⊨ φ


theorem sentence_transfer (φ : Lang.Sentence) : Models (liftExp U E) φ ↔ Models E φ
  := by sorry

variable [CharZero F]

def index (U : Ultrafilter ℕ) (F : Type u) [Field F] : Up U F := ↑(fun m : ℕ => (m : F))

theorem lift_witness (hu : (U : Filter ℕ) ≤ atTop) {t a : F} (tn : t ≠ 0)
    (ht : E.exp t = 1) (ha : E.exp a = 2) :
    Witness (liftExp U E) ↑t ↑a (index U F)
  := by sorry

theorem ultrapower_bound (hu : (U : Filter ℕ) ≤ atTop) :
    ∃ a : F, E.exp a = 2 ∧ Conclusion (liftExp U E) ↑a (index U F)
  := by sorry

theorem ultrapower_not_SPOK (hu : (U : Filter ℕ) ≤ atTop) : ¬ SPOK (liftExp U E)
  := by sorry

end KZ
end

/-! Preservation of algebraic closure, failure of axiomatizability and a uniformity test. -/
noncomputable section
open FirstOrder FirstOrder.Language Polynomial Filter
namespace KZ
universe u
attribute [local instance] upField upChar
variable {F : Type u} [Field F] (U : Ultrafilter ℕ)

variable [CharZero F] (E : ExpMap F)

theorem td_finite {n : ℕ} (x : Fin n → F) : td E x < Cardinal.aleph0
  := by sorry

theorem up_closed [IsAlgClosed F] : IsAlgClosed (Up U F)
  := by sorry

theorem elementary_countermodel [IsAlgClosed F] :
    ∃ (K : Type u) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (D : ExpMap K),
      (∀ φ : Lang.Sentence, Models D φ ↔ Models E φ) ∧
      (∃ a r, Conclusion D a r) ∧ ¬ SPOK D
  := by sorry

theorem no_axiomatization [IsAlgClosed F] (hE : SPOK E) :
    ¬ ∃ T : Set Lang.Sentence,
      ∀ (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (D : ExpMap K),
        SPOK D ↔ ∀ φ ∈ T, Models D φ
  := by sorry

/-- Existence of a standard integer character vanishing on the exponential pair. -/
def PairRel (a r : F) : Prop :=
  ∃ p q : ℤ, (p ≠ 0 ∨ q ≠ 0) ∧ E.exp (((p:F) + (q:F)*r)*a) = 1

theorem no_uniform_formula (hu : (U : Filter ℕ) ≤ atTop) {t a : F} (tn : t ≠ 0)
    (ht : E.exp t = 1) (ha : E.exp a = 2) :
    ¬ ∃ φ : Lang.Formula (Option Bool),
      (∀ m : ℕ, SatAt E (pars t a) m φ ↔ PairRel E a m) ∧
      (SatAt (liftExp U E) (pars ↑t ↑a) (index U F) φ ↔
        PairRel (liftExp U E) ↑a (index U F))
  := by sorry

end KZ
end

/-! A named nonprincipal ultrafilter, kernel multipliers and the usual complex exponential. -/
noncomputable section
open Filter
namespace KZ
attribute [local instance] upField upChar
universe u
variable {F : Type u} [Field F] (U : Ultrafilter ℕ) (E : ExpMap F)

def multiplier (z : F) : Prop := ∀ w, E.exp w = 1 → E.exp (z*w) = 1

/-- An unconditional instance over the ordinary complex exponential field. -/
def cexp : ExpMap ℂ where
  exp := Complex.exp
  zero := Complex.exp_zero
  add := Complex.exp_add
  onto := fun z hz => ⟨Complex.log z, Complex.exp_log hz⟩

def V₀ := Ultrafilter.of (atTop : Filter ℕ)

theorem V₀_large : (V₀ : Filter ℕ) ≤ atTop := Ultrafilter.of_le _

theorem complex_example :
    IsAlgClosed (Up V₀ ℂ) ∧
    (∀ φ, Models (liftExp V₀ cexp) φ ↔ Models cexp φ) ∧
    Conclusion (liftExp V₀ cexp) ↑(Complex.log 2) (index V₀ ℂ) ∧
    ¬ SPOK (liftExp V₀ cexp)
  := by sorry

end KZ
end

open scoped IntermediateField.algebraAdjoinAdjoin
/-! Reduction for a standard kernel, with the ordinary Schanuel property as input. -/
noncomputable section
namespace KZ
universe u
variable {F : Type u} [Field F] [CharZero F] (E : ExpMap F)
open IntermediateField

def standardKernel : Prop :=
  ∃ t : F, t ≠ 0 ∧ E.exp t = 1 ∧ ∀ z ∈ ker E, ∃ m : ℤ, z = m • t

def ordinarySC : Prop :=
  ∀ (n : ℕ) (x : Fin n → F), Module.finrank ℚ (Submodule.span ℚ (Set.range x)) ≤
    (Algebra.trdeg ℚ (adjoin ℚ (Set.range x ∪ Set.range (E.exp ∘ x)))).toNat

theorem standard_SC_SPOK (hk : standardKernel E) (hsc : ordinarySC E) : SPOK E
  := by sorry

theorem standard_SC_non_elementary [IsAlgClosed F] (hk : standardKernel E) (hsc : ordinarySC E) :
    ¬ ∃ T : Set Lang.Sentence,
      ∀ (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (D : ExpMap K),
        SPOK D ↔ ∀ φ ∈ T, Models D φ := by sorry

end KZ
end

/-! Explicit numerical statements for the canonical complex ultrapower. -/
noncomputable section
namespace KZ
attribute [local instance] upField upChar

def cx (d : ℕ) := tuple (↑(Complex.log 2) : Up V₀ ℂ) (index V₀ ℂ) d

theorem complex_deficit (d : ℕ) :
    td (liftExp V₀ cexp) (cx d) ≤ 1 ∧
    ld (liftExp V₀ cexp) (cx d) = d + 1 ∧
    delta (liftExp V₀ cexp) (cx d) ≤ -(d : ℤ) := by sorry

theorem complex_unbounded (bound : ℤ) :
    ∃ d : ℕ, delta (liftExp V₀ cexp) (cx d) < bound
  := by sorry

end KZ
end

/-! Elementary embeddings and satisfaction of arbitrary theories. -/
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
    FORealize (liftExp U E) φ (fun i => (↑(x i) : Up U F)) ↔ FORealize E φ x := by sorry

/-- Elementary embeddings in the exponential-ring language. -/
abbrev ExpElementaryEmbedding {K : Type u} [Field K] [CharZero K]
    (E : ExpMap F) (D : ExpMap K) :=
  @Language.ElementaryEmbedding Lang F K (model E) (model D)

/-- The diagonal embedding sends each element to its constant sequence. -/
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
    eApply E (liftExp U E) (diagonalElementary U E) x = (↑x : Up U F) := by sorry

/-- A witness over the images of the prescribed kernel element and logarithm of two. -/
theorem elementary_extension_witness (E : ExpMap F) [IsAlgClosed F]
    {t a : F} (tn : t ≠ 0) (ht : E.exp t = 1) (ha : E.exp a = 2) :
    ∃ (K : Type u) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K)
      (D : ExpMap K) (e : ExpElementaryEmbedding E D) (r : K),
      Witness D (eApply E D e t) (eApply E D e a) r ∧ ¬ SPOK D := by sorry

/-- The existential extension statement itself requires no SPOK premise. -/
theorem elementary_extension_failure (E : ExpMap F) [IsAlgClosed F] :
    ∃ (K : Type u) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K)
      (D : ExpMap K), Nonempty (ExpElementaryEmbedding E D) ∧ ¬ SPOK D := by sorry

/-- Mathlib theory satisfaction, not an abstract transfer predicate. -/
def FOTheoryModels (E : ExpMap F) (T : Lang.Theory) : Prop :=
  letI := model E
  F ⊨ T

theorem diagonal_theory (U : Ultrafilter ℕ) (E : ExpMap F) (T : Lang.Theory) :
    FOTheoryModels (liftExp U E) T ↔ FOTheoryModels E T := by sorry

/-- If the printed SPOK class is nonempty among ELA-fields in universe u,
no first-order exponential-ring theory axiomatizes it. -/
theorem no_first_order_theory (E : ExpMap F) [IsAlgClosed F] (hE : SPOK E) :
    ¬ ∃ T : Lang.Theory,
      ∀ (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (D : ExpMap K),
        SPOK D ↔ FOTheoryModels D T := by sorry

end KZ
end
end
