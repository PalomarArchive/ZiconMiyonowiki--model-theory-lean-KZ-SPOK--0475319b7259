module
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.ModelTheory.Ultraproducts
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

omit [CharZero F] in
lemma exp_nsmul (x : F) (n : ℕ) : E.exp (n • x) = E.exp x ^ n := by
  induction n with
  | zero => simp [E.zero]
  | succ n ih => rw [succ_nsmul, E.add, ih, pow_succ]

omit [CharZero F] in
lemma neg_ker {x : F} (h : E.exp x = 1) : E.exp (-x) = 1 := by
  simpa [h, E.zero] using (E.add (-x) x).symm

omit [CharZero F] in
lemma int_ker {x : F} (h : E.exp x = 1) (z : ℤ) : E.exp (z • x) = 1 := by
  cases z with
  | ofNat n => simp only [Int.ofNat_eq_natCast, natCast_zsmul, exp_nsmul, h, one_pow]
  | negSucc n =>
    change E.exp ((-((↑(n+1 : ℕ)) : ℤ)) • x) = 1
    rw [neg_smul]
    apply neg_ker
    rw [natCast_zsmul, exp_nsmul, h, one_pow]

lemma choose_params : ∃ t a : F, t ≠ 0 ∧ E.exp t = 1 ∧ E.exp a = 2 := by
  obtain ⟨b, hb⟩ := E.onto (-1) (by simp)
  obtain ⟨a, ha⟩ := E.onto 2 (by norm_num)
  have bn : b ≠ 0 := by
    intro h
    rw [h, E.zero] at hb
    norm_num at hb
  exact ⟨b+b, a, by rw [← two_mul]; exact mul_ne_zero (by norm_num) bn,
    by rw [E.add, hb]; simp, ha⟩

lemma no_period {a : F} (ha : E.exp a = 2) (z : ℤ) (hz : z ≠ 0) :
    E.exp ((z : F) * a) ≠ 1 := by
  have aux (n : ℕ) (hn : n ≠ 0) : E.exp ((n : F) * a) ≠ 1 := by
    rw [← nsmul_eq_mul, exp_nsmul, ha]
    have h : (2 : ℕ)^n ≠ 1 := ne_of_gt (one_lt_pow₀ (by decide) hn)
    exact_mod_cast h
  cases z with
  | ofNat n => simpa using aux n (by simpa using hz)
  | negSucc n =>
    change E.exp (((-((↑(n+1 : ℕ)) : ℤ) : ℤ) : F) * a) ≠ 1
    rw [Int.cast_neg, Int.cast_natCast, neg_mul]
    intro h
    exact aux (n+1) (Nat.succ_ne_zero _) (by simpa using neg_ker E h)

lemma clear_kernel {x : F} (hx : x ∈ space E) :
    ∃ n : ℕ, n ≠ 0 ∧ E.exp (n • x) = 1 := by
  unfold space at hx
  induction hx using Submodule.span_induction with
  | mem x h => exact ⟨1, one_ne_zero, by rw [one_smul]; exact h⟩
  | zero => exact ⟨1, one_ne_zero, by simp [E.zero]⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨m, hm, ex⟩ := ihx
    obtain ⟨n, hn, ey⟩ := ihy
    refine ⟨m*n, mul_ne_zero hm hn, ?_⟩
    rw [smul_add, E.add, mul_comm m n, mul_smul, exp_nsmul, ex,
      mul_comm n m, mul_smul, exp_nsmul, ey, one_pow, one_pow, one_mul]
  | smul q x _ ih =>
    obtain ⟨n, hn, he⟩ := ih
    refine ⟨q.den*n, mul_ne_zero q.den_ne_zero hn, ?_⟩
    rw [mul_smul, smul_comm n q, ← Nat.cast_smul_eq_nsmul ℚ, ← mul_smul,
      Rat.den_mul_eq_num, Int.cast_smul_eq_zsmul]
    exact int_ker E he _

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

lemma eventual_eval (p : ℤ[X]) (hp : p ≠ 0) :
    ∀ᶠ m : ℕ in atTop, p.eval (m : ℤ) ≠ 0 := by
  obtain ⟨b, hb⟩ := p.roots.toFinset.finite_toSet.bddAbove
  filter_upwards [eventually_gt_atTop b.toNat] with m hm
  intro h
  have h' : (m : ℤ) ≤ b := hb (Multiset.mem_toFinset.mpr ((mem_roots hp).mpr h))
  omega

lemma eventual_test {t a : F} (ht : E.exp t = 1) (ha : E.exp a = 2) (i : Test) :
    ∀ᶠ m : ℕ in atTop, Holds E t a (m : F) i := by
  have ht' (k : ℕ) : E.exp (t * (k : F)) = 1 := by
    rw [mul_comm, ← nsmul_eq_mul, exp_nsmul, ht, one_pow]
  cases i with
  | ratio => exact Eventually.of_forall ht'
  | power j =>
    apply Eventually.of_forall
    intro m
    change E.exp (t * E.exp ((m:F)^j * a)) = 1
    rw [← Nat.cast_pow, ← nsmul_eq_mul, exp_nsmul, ha]
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using ht' (2^(m^j))
  | avoid p hp =>
    filter_upwards [eventual_eval p hp] with m hm
    change E.exp (value p (m:F) * a) ≠ 1
    have he : value p (m:F) = ↑(p.eval (m : ℤ)) := by
      simp [value]
    rw [he]
    exact no_period E ha _ hm

end KZ
end

/-! The two dimensions are computed in different ambient objects. -/
noncomputable section
open Polynomial
open scoped IntermediateField.algebraAdjoinAdjoin
namespace KZ
universe u
variable {F : Type u} [Field F] [CharZero F]

omit [CharZero F] in
lemma single_bound (k : Type u) [Field k] [Algebra k F] (a : F) :
    Algebra.trdeg k (IntermediateField.adjoin k {a}) ≤ 1 := by
  rw [← trdeg_add_eq k (Algebra.adjoin k ({a} : Set F)), trdeg_eq_zero (R := Algebra.adjoin k {a}),
    add_zero]
  refine le_trans (le_of_eq (congrArg (fun S : Subalgebra k F => Algebra.trdeg k S)
    (Algebra.adjoin_singleton_eq_range_aeval k a))) ?_
  have h := trdeg_le_of_surjective (aeval (R := k) a).rangeRestrict
    (aeval (R := k) a).rangeRestrict_surjective
  simpa using h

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

lemma ratio_mem {t y : F} (tn : t ≠ 0) (ht : E.exp t = 1) (hy : E.exp (t*y) = 1) :
    y ∈ base E := by
  have h₁ : t ∈ base E := IntermediateField.subset_adjoin ℚ (ker E) ht
  have h₂ : t*y ∈ base E := IntermediateField.subset_adjoin ℚ (ker E) hy
  simpa [mul_div_cancel_left₀ _ tn] using (base E).div_mem h₂ h₁

lemma graph_eq {t a r : F} (h : Witness E t a r) (d : ℕ) :
    graphField E (tuple a r d) = IntermediateField.adjoin (base E) {a} := by
  obtain ⟨tn, ht, _, hi⟩ := h
  let M := IntermediateField.adjoin (base E) {a}
  have incl (y : F) (hy : y ∈ base E) : y ∈ M :=
    M.algebraMap_mem (⟨y, hy⟩ : base E)
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro y (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact M.mul_mem (pow_mem (incl r (ratio_mem E tn ht (hi .ratio))) _)
        (IntermediateField.mem_adjoin_simple_self _ _)
    · exact incl _ (ratio_mem E tn ht (hi (.power i.val)))
  · apply IntermediateField.adjoin_simple_le_iff.mpr
    apply IntermediateField.subset_adjoin
    exact Or.inl ⟨0, by simp [tuple]⟩

lemma clear_coeff {n : ℕ} (q : Fin n → ℚ) :
    ∃ (N : ℕ) (z : Fin n → ℤ), N ≠ 0 ∧ ∀ i, (z i : ℚ) = N * q i := by
  let N := ∏ i, (q i).den
  have hn : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (q i).den_ne_zero
  have h (i : Fin n) : ∃ z : ℤ, (z : ℚ) = N * q i := by
    obtain ⟨m, hm⟩ : (q i).den ∣ N :=
      Finset.dvd_prod_of_mem (fun i => (q i).den) (Finset.mem_univ i)
    refine ⟨m*(q i).num, ?_⟩
    rw [hm, Nat.cast_mul, mul_comm _ (m : ℚ), mul_assoc, Rat.den_mul_eq_num,
      Int.cast_mul, Int.cast_natCast]
  choose z hz using h
  exact ⟨N, z, hn, hz⟩

lemma polynomial_outside {t a r : F} (h : Witness E t a r) (p : ℤ[X])
    (hp : p ≠ 0) : value p r * a ∉ space E := by
  intro hb
  obtain ⟨n, hn, he⟩ := clear_kernel E hb
  have hn' : C (n : ℤ) ≠ 0 := by simp [hn]
  apply h.2.2.2 (.avoid (C (n : ℤ) * p) (mul_ne_zero hn' hp))
  rw [nsmul_eq_mul] at he
  unfold value
  rw [eval₂_mul, eval₂_C, map_natCast, mul_assoc]
  exact he

lemma independent {t a r : F} (h : Witness E t a r) (d : ℕ) :
    LinearIndependent ℚ (fun i => (space E).mkQ (tuple a r d i)) := by
  rw [Fintype.linearIndependent_iff]
  intro q hq i
  obtain ⟨N,z,hn,hz⟩ := clear_coeff q
  have hz0 : (∑ j, z j • tuple a r d j) ∈ space E := by
    apply (Submodule.Quotient.mk_eq_zero (space E)).mp
    rw [← Submodule.mkQ_apply, map_sum]
    simp_rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℚ, hz, mul_smul]
    rw [← Finset.smul_sum, hq, smul_zero]
  let p : ℤ[X] := ∑ j, monomial j.val (z j)
  have he : value p r * a = ∑ j, z j • tuple a r d j := by
    simp only [value, p, eval₂_finsetSum, eval₂_monomial, Finset.sum_mul,
      tuple, zsmul_eq_mul, Int.coe_castRingHom, mul_assoc]
  have hp : p = 0 := by
    by_contra hne
    exact polynomial_outside E h p hne (he.symm ▸ hz0)
  have hc : p.coeff i.val = z i := by
    unfold p
    rw [finsetSum_coeff]
    simp [coeff_monomial, Finsupp.single_apply, Fin.val_inj]
  rw [hp, coeff_zero] at hc
  have hi := hz i
  rw [← hc, Int.cast_zero] at hi
  exact (mul_eq_zero.mp hi.symm).resolve_left (by exact_mod_cast hn)

/-- A single witness controls every initial segment, including the binary one. -/
def Conclusion (a r : F) : Prop :=
  E.exp a = 2 ∧ r ∈ base E ∧ ∀ d : ℕ,
    td E (tuple a r d) ≤ 1 ∧ ld E (tuple a r d) = d+1 ∧
    delta E (tuple a r d) ≤ -(d : ℤ)

theorem compute {t a r : F} (h : Witness E t a r) : Conclusion E a r := by
  refine ⟨h.2.2.1, ratio_mem E h.1 h.2.1 (h.2.2.2 .ratio), fun d => ?_⟩
  have ht : td E (tuple a r d) ≤ 1 := by
    unfold td
    rw [graph_eq E h]
    exact single_bound (base E) a
  have hl : ld E (tuple a r d) = d+1 := by
    unfold ld
    rw [finrank_span_eq_card (independent E h d), Fintype.card_fin]
  refine ⟨ht, hl, ?_⟩
  have hb := Cardinal.toNat_le_toNat ht (by simp)
  rw [Cardinal.one_toNat] at hb
  unfold delta
  rw [hl]
  omega

lemma fails {a r : F} (h : Conclusion E a r) : ¬ SPOK E := by
  intro hs
  have h₁ := (h.2.2 1).2.2
  have h₂ := hs 2 (tuple a r 1)
  omega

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

abbrev Tm := Lang.Term (Option Bool)
def pars (t a : F) (b : Bool) := if b then a else t
def ev (t a r : F) (v : Tm) : F :=
  letI := model E
  v.realize (fun o => o.elim r (pars t a))

def plusT (v w : Tm) : Tm := .func Sym.add ![v,w]
def timesT (v w : Tm) : Tm := .func Sym.mul ![v,w]
def negT (v : Tm) : Tm := .func Sym.neg (fun _ => v)
def expT (v : Tm) : Tm := .func Sym.exp (fun _ => v)
def zeroT : Tm := .func Sym.zero Fin.elim0
def oneT : Tm := .func Sym.one Fin.elim0
def Xr : Tm := .var none
def Xt : Tm := .var (some false)
def Xa : Tm := .var (some true)
def powT (v : Tm) : ℕ → Tm
  | 0 => oneT
  | n+1 => timesT (powT v n) v
def natT : ℕ → Tm
  | 0 => zeroT
  | n+1 => plusT (natT n) oneT
def intT : ℤ → Tm
  | .ofNat n => natT n
  | .negSucc n => negT (natT (n+1))

variable (t a r : F)

@[simp] lemma ev_plus (v w) : ev E t a r (plusT v w) = ev E t a r v + ev E t a r w := rfl
@[simp] lemma ev_times (v w) : ev E t a r (timesT v w) = ev E t a r v * ev E t a r w := rfl
@[simp] lemma ev_neg (v) : ev E t a r (negT v) = -ev E t a r v := rfl
@[simp] lemma ev_exp (v) : ev E t a r (expT v) = E.exp (ev E t a r v) := rfl
@[simp] lemma ev_zero : ev E t a r zeroT = 0 := rfl
@[simp] lemma ev_one : ev E t a r oneT = 1 := rfl
@[simp] lemma ev_Xr : ev E t a r Xr = r := rfl
@[simp] lemma ev_Xt : ev E t a r Xt = t := rfl
@[simp] lemma ev_Xa : ev E t a r Xa = a := rfl

@[simp] lemma ev_pow (v : Tm) (n : ℕ) : ev E t a r (powT v n) = ev E t a r v ^ n := by
  induction n with
  | zero => simp [powT]
  | succ n ih => rw [powT, ev_times, ih, pow_succ]

@[simp] lemma ev_nat (n : ℕ) : ev E t a r (natT n) = n := by
  induction n with
  | zero => simp [natT]
  | succ n ih => simp [natT, ih]

@[simp] lemma ev_int (z : ℤ) : ev E t a r (intT z) = z := by
  cases z <;> simp [intT, Int.negSucc_eq]

/-- The same syntactic term works in every characteristic-zero field. -/
lemma poly_rep (p : ℤ[X]) :
    ∃ v : Tm, ∀ {K : Type u} [Field K] [CharZero K] (D : ExpMap K) (b c x : K),
      ev D b c x v = value p x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨v,hv⟩ := hp
    obtain ⟨w,hw⟩ := hq
    refine ⟨plusT v w, ?_⟩
    intro K _ _ D b c x
    rw [ev_plus, hv, hw]
    exact (eval₂_add _ _).symm
  | monomial n z =>
    refine ⟨timesT (intT z) (powT Xr n), ?_⟩
    intro K _ _ D b c x
    simp [value, eval₂_monomial]

variable [CharZero F]
lemma formula_rep (i : Test) :
    ∃ φ : Lang.Formula (Option Bool), ∀ r, SatAt E (pars t a) r φ ↔ Holds E t a r i := by
  let _ := model E
  cases i with
  | ratio =>
    refine ⟨(expT (timesT Xt Xr)).equal oneT, fun r => ?_⟩
    exact Formula.realize_equal
  | power j =>
    refine ⟨(expT (timesT Xt (expT (timesT (powT Xr j) Xa)))).equal oneT, fun r => ?_⟩
    unfold SatAt
    rw [Formula.realize_equal]
    change ev E t a r (expT (timesT Xt (expT (timesT (powT Xr j) Xa)))) =
      ev E t a r oneT ↔ _
    simp [Holds]
  | avoid p hp =>
    obtain ⟨v,hv⟩ := poly_rep.{u} p
    refine ⟨((expT (timesT v Xa)).equal oneT).not, fun r => ?_⟩
    unfold SatAt
    rw [Formula.realize_not, Formula.realize_equal]
    change ev E t a r (expT (timesT v Xa)) ≠ ev E t a r oneT ↔ _
    simp [Holds, hv]

theorem saturated_witness (hs : OmegaSaturated E) : ∃ t a r, Witness E t a r := by
  obtain ⟨t,a,tn,ht,ha⟩ := choose_params E
  choose p hp using formula_rep E t a
  have hfin (s : Finset Test) : ∃ r, ∀ i ∈ s, SatAt E (pars t a) r (p i) := by
    have evs : ∀ᶠ m : ℕ in atTop, ∀ i ∈ s, Holds E t a (m : F) i :=
      (eventually_all_finset s).mpr fun i _ => eventual_test E ht ha i
    obtain ⟨m,hm⟩ := evs.exists
    exact ⟨m, fun i hi => (hp i _).mpr (hm i hi)⟩
  obtain ⟨r,hr⟩ := hs (pars t a) p hfin
  exact ⟨t,a,r,tn,ht,ha, fun i => (hp i r).mp (hr i)⟩

theorem saturated_bound (hs : OmegaSaturated E) : ∃ a r, Conclusion E a r := by
  obtain ⟨_,a,r,h⟩ := saturated_witness E hs
  exact ⟨a,r,compute E h⟩

theorem saturated_not_SPOK (hs : OmegaSaturated E) : ¬ SPOK E := by
  obtain ⟨_,_,h⟩ := saturated_bound E hs
  exact fails E h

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

lemma model_eq : model (liftExp U E) = ultramodel U E := by
  let _ : Lang.Structure F := model E
  have eq : @(model (liftExp U E)).funMap = @(ultramodel U E).funMap := by
    funext n s v
    have ex (i : Fin n) : ∃ f : ℕ → F, (↑f : Up U F) = v i :=
      Quotient.exists_rep (v i)
    choose f hf using ex
    rw [← funext hf]
    refine Eq.trans ?_ (Ultraproduct.funMap_cast (L := Lang)
      (M := fun _ => F) (u := U) s f).symm
    cases s <;> rfl
  have rel : @(model (liftExp U E)).RelMap = @(ultramodel U E).RelMap := by
    funext n e
    exact nomatch e
  exact congr (congrArg (@Language.Structure.mk Lang (Up U F)) eq) rel

def Models (φ : Lang.Sentence) : Prop :=
  letI := model E
  F ⊨ φ

theorem sentence_transfer (φ : Lang.Sentence) : Models (liftExp U E) φ ↔ Models E φ := by
  unfold Models
  rw [model_eq U E]
  let _ : Lang.Structure F := model E
  exact (Ultraproduct.sentence_realize (M := fun _ => F) (u := U) φ).trans eventually_const

variable [CharZero F]

omit [CharZero F] in
lemma value_lift (p : ℤ[X]) (f : ℕ → F) :
    value p (↑f : Up U F) = ↑(fun m => value p (f m)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    unfold value at *
    simp only [eval₂_add, hp, hq]
    rfl
  | monomial n z =>
    simp only [value, eval₂_monomial]
    rfl

def index (U : Ultrafilter ℕ) (F : Type u) [Field F] : Up U F := ↑(fun m : ℕ => (m : F))

theorem lift_witness (hu : (U : Filter ℕ) ≤ atTop) {t a : F} (tn : t ≠ 0)
    (ht : E.exp t = 1) (ha : E.exp a = 2) :
    Witness (liftExp U E) ↑t ↑a (index U F) := by
  refine ⟨fun eq => tn (Germ.const_inj.mp eq), ?_, ?_, ?_⟩
  · exact (Germ.coe_eq (f := fun _ => E.exp t) (g := fun _ => 1)).mpr
      (Eventually.of_forall fun _ => ht)
  · exact (Germ.coe_eq (f := fun _ => E.exp a) (g := fun _ => 2)).mpr
      (Eventually.of_forall fun _ => ha)
  · intro i
    have h := (eventual_test E ht ha i).filter_mono hu
    cases i with
    | ratio =>
      exact (Germ.coe_eq (f := fun m : ℕ => E.exp (t * (m:F)))
        (g := fun _ => 1)).mpr h
    | power j =>
      exact (Germ.coe_eq (f := fun m : ℕ => E.exp (t * E.exp ((m:F)^j*a))) (g := fun _ => 1)).mpr h
    | avoid p hp =>
      simp only [Holds, index, value_lift]
      intro he
      have heq := (Germ.coe_eq (f := fun m : ℕ => E.exp (value p (m:F)*a))
        (g := fun _ => 1) (l := (U : Filter ℕ))).mp he
      obtain ⟨m,hm,hm'⟩ := (h.and heq).exists
      exact hm hm'

theorem ultrapower_bound (hu : (U : Filter ℕ) ≤ atTop) :
    ∃ a : F, E.exp a = 2 ∧ Conclusion (liftExp U E) ↑a (index U F) := by
  obtain ⟨t,a,tn,ht,ha⟩ := choose_params E
  exact ⟨a,ha,compute _ (lift_witness U E hu tn ht ha)⟩

theorem ultrapower_not_SPOK (hu : (U : Filter ℕ) ≤ atTop) : ¬ SPOK (liftExp U E) := by
  obtain ⟨_,_,h⟩ := ultrapower_bound U E hu
  exact fails _ h

end KZ
end

/-! Preservation of algebraic closure, failure of axiomatizability and a uniformity test. -/
noncomputable section
open FirstOrder FirstOrder.Language Polynomial Filter
namespace KZ
universe u
attribute [local instance] upField upChar
variable {F : Type u} [Field F] (U : Ultrafilter ℕ)

lemma lift_poly (p : (Up U F)[X]) :
    ∃ q : ℕ → F[X], ∀ f : ℕ → F, p.eval (↑f : Up U F) = ↑(fun m => (q m).eval (f m)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨p',hp'⟩ := hp
    obtain ⟨q',hq'⟩ := hq
    refine ⟨fun m => p' m + q' m, fun f => ?_⟩
    simp only [eval_add, hp', hq']
    rfl
  | monomial n z =>
    induction z using Germ.inductionOn with
    | h g =>
      exact ⟨fun m => monomial n (g m), fun f => by simp only [eval_monomial]; rfl⟩

variable [CharZero F] (E : ExpMap F)

theorem td_finite {n : ℕ} (x : Fin n → F) : td E x < Cardinal.aleph0 := by
  have h : (graphField E x).FG :=
    IntermediateField.fg_adjoin_of_finite ((Set.finite_range x).union (Set.finite_range _))
  let _ : Algebra.EssFiniteType (base E) (graphField E x) :=
    IntermediateField.essFiniteType_iff.mpr h
  exact trdeg_lt_aleph0 (base E) (graphField E x)

theorem up_closed [IsAlgClosed F] : IsAlgClosed (Up U F) := by
  apply IsAlgClosed.of_exists_root
  intro p _ hi
  obtain ⟨q,hq⟩ := lift_poly U p
  have big : ∀ᶠ m in U, (q m).degree ≠ 0 := by
    apply Ultrafilter.eventually_not.mpr
    intro bad
    have he : p = C (p.eval 0) := by
      let _ : Infinite (Up U F) := Infinite.of_injective (Nat.cast : ℕ → Up U F)
        Nat.cast_injective
      apply Polynomial.funext
      intro x
      rw [eval_C]
      induction x using Germ.inductionOn with
      | h f =>
        rw [hq, show (0 : Up U F) = ↑(fun _ : ℕ => (0:F)) from rfl, hq]
        apply Germ.coe_eq.mpr
        filter_upwards [bad] with m hm
        rw [eq_C_of_degree_eq_zero hm, eval_C, eval_C]
    exact (not_lt_of_ge (he ▸ degree_C_le)) (degree_pos_of_irreducible hi)
  have ex (m : ℕ) : ∃ x : F, (q m).degree ≠ 0 → (q m).eval x = 0 := by
    by_cases h : (q m).degree = 0
    · exact ⟨0, fun ne => (ne h).elim⟩
    obtain ⟨x,hx⟩ := IsAlgClosed.exists_root (q m) h
    exact ⟨x, fun _ => hx⟩
  choose f hf using ex
  refine ⟨↑f, ?_⟩
  rw [hq]
  exact (Germ.coe_eq (g := fun _ => 0)).mpr (big.mono hf)

/-- Every ELA-field has an elementarily equivalent ELA-field with unbounded deficits. -/
theorem elementary_countermodel [IsAlgClosed F] :
    ∃ (K : Type u) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (D : ExpMap K),
      (∀ φ : Lang.Sentence, Models D φ ↔ Models E φ) ∧
      (∃ a r, Conclusion D a r) ∧ ¬ SPOK D := by
  let V := Ultrafilter.of (atTop : Filter ℕ)
  have hv : (V : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨a,_,ha⟩ := ultrapower_bound V E hv
  exact ⟨Up V F, upField V, upChar V, up_closed V, liftExp V E,
    sentence_transfer V E, ⟨↑a, index V F, ha⟩, ultrapower_not_SPOK V E hv⟩

theorem no_axiomatization [IsAlgClosed F] (hE : SPOK E) :
    ¬ ∃ T : Set Lang.Sentence,
      ∀ (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (D : ExpMap K),
        SPOK D ↔ ∀ φ ∈ T, Models D φ := by
  rintro ⟨T,hT⟩
  obtain ⟨K,_,_,_,D,he,_,hn⟩ := elementary_countermodel E
  exact hn ((hT K D).mpr fun φ hφ => (he φ).mpr ((hT F E).mp hE φ hφ))

/-- Existence of a standard integer character vanishing on the exponential pair. -/
def PairRel (a r : F) : Prop :=
  ∃ p q : ℤ, (p ≠ 0 ∨ q ≠ 0) ∧ E.exp (((p:F) + (q:F)*r)*a) = 1

omit [CharZero F] in
lemma rel_nat (a : F) (m : ℕ) : PairRel E a m := by
  exact ⟨-(m:ℤ), 1, Or.inr one_ne_zero, by simp [E.zero]⟩

omit [CharZero F] in
lemma witness_no_rel {t a r : F} (h : Witness E t a r) : ¬ PairRel E a r := by
  rintro ⟨p,q,hpq,he⟩
  have hn : C p + C q * X ≠ (0 : ℤ[X]) := by
    intro hz
    have hp : p = 0 := by simpa using congrArg (eval 0) hz
    have hq : q = 0 := by simpa [hp] using congrArg (eval 1) hz
    simp [hp,hq] at hpq
  apply h.2.2.2 (.avoid _ hn)
  unfold value
  rw [eval₂_add, eval₂_mul, eval₂_C, eval₂_C, eval₂_X]
  exact he

omit [CharZero F] in
lemma transfer_at (t a : F) (f : ℕ → F) (φ : Lang.Formula (Option Bool)) :
    SatAt (liftExp U E) (pars ↑t ↑a) (↑f : Up U F) φ ↔
      ∀ᶠ m in U, SatAt E (pars t a) (f m) φ := by
  unfold SatAt
  rw [model_eq U E]
  let _ : Lang.Structure F := model E
  let v : Option Bool → ℕ → F := fun o m => o.elim (f m) (pars t a)
  have hv : (fun o : Option Bool => o.elim (↑f : Up U F) (pars ↑t ↑a)) =
      fun o => (↑(v o) : Up U F) := by
    funext o
    match o with
    | none | some false | some true => rfl
  rw [hv]
  exact Ultraproduct.realize_formula_cast (M := fun _ => F) (u := U) φ v

theorem no_uniform_formula (hu : (U : Filter ℕ) ≤ atTop) {t a : F} (tn : t ≠ 0)
    (ht : E.exp t = 1) (ha : E.exp a = 2) :
    ¬ ∃ φ : Lang.Formula (Option Bool),
      (∀ m : ℕ, SatAt E (pars t a) m φ ↔ PairRel E a m) ∧
      (SatAt (liftExp U E) (pars ↑t ↑a) (index U F) φ ↔
        PairRel (liftExp U E) ↑a (index U F)) := by
  rintro ⟨φ,hf,huφ⟩
  apply witness_no_rel _ (lift_witness U E hu tn ht ha)
  exact huφ.mp ((transfer_at U E t a (fun m : ℕ => (m:F)) φ).mpr
    (Eventually.of_forall fun m => (hf m).mpr (rel_nat E a m)))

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

lemma index_multiplier : multiplier (liftExp U E) (index U F) := by
  intro w
  induction w using Germ.inductionOn with
  | h f =>
    intro hw
    have h := (Germ.coe_eq (l := (U : Filter ℕ)) (f := fun m => E.exp (f m))
      (g := fun _ => 1)).mp hw
    apply (Germ.coe_eq (f := fun m : ℕ => E.exp ((m:F) * f m)) (g := fun _ => 1)).mpr
    filter_upwards [h] with m hm
    rw [← nsmul_eq_mul, exp_nsmul, hm, one_pow]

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
    ¬ SPOK (liftExp V₀ cexp) := by
  obtain ⟨t,_,tn,ht,_⟩ := choose_params cexp
  have ha : cexp.exp (Complex.log 2) = 2 := Complex.exp_log (by norm_num)
  have h := compute _ (lift_witness V₀ cexp V₀_large tn ht ha)
  exact ⟨up_closed V₀, sentence_transfer V₀ cexp, h, fails _ h⟩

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

lemma rank_lost {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module ℚ V] [Module ℚ W]
    (g : V →ₗ[ℚ] W) {n : ℕ} (x : Fin n → V) {t : V} (tn : t ≠ 0) (ht : g t = 0) :
    Module.finrank ℚ (Submodule.span ℚ (Set.range fun i => g (x i))) + 1 ≤
    Module.finrank ℚ (Submodule.span ℚ (insert t (Set.range x))) := by
  let S := Submodule.span ℚ (insert t (Set.range x))
  let _ : Module.Finite ℚ S := Module.Finite.span_of_finite ℚ
    ((Set.finite_range x).insert t)
  let f : S →ₗ[ℚ] W := g.comp S.subtype
  have hm : t ∈ S := Submodule.subset_span (Set.mem_insert _ _)
  let w : LinearMap.ker f := ⟨⟨t,hm⟩, ht⟩
  have hw : w ≠ 0 := fun he => tn (congrArg (fun v : LinearMap.ker f => v.val.val) he)
  let _ : Nontrivial (LinearMap.ker f) := ⟨⟨w,0,hw⟩⟩
  have h1 : 1 ≤ Module.finrank ℚ (LinearMap.ker f) := Module.finrank_pos
  have h2 : Submodule.span ℚ (Set.range fun i => g (x i)) ≤ LinearMap.range f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨⟨x i, Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self i))⟩, rfl⟩
  exact (Nat.add_le_add (Submodule.finrank_mono h2) h1).trans_eq f.finrank_range_add_finrank_ker

lemma add_period_dim {n : ℕ} (x : Fin n → F) {t : F} (tn : t ≠ 0) (ht : E.exp t = 1) :
    ld E x + 1 ≤ Module.finrank ℚ (Submodule.span ℚ (insert t (Set.range x))) := by
  apply rank_lost (space E).mkQ x tn
  exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span (show t ∈ ker E from ht))

set_option maxHeartbeats 1200000 in
theorem standard_SC_SPOK (hk : standardKernel E) (hsc : ordinarySC E) : SPOK E := by
  obtain ⟨t,tn,ht,hk⟩ := hk
  have sub : base E ≤ adjoin ℚ {t} := by
    apply adjoin_le_iff.mpr
    intro z hz
    obtain ⟨m,rfl⟩ := hk z hz
    exact zsmul_mem (mem_adjoin_simple_self ℚ t) m
  have hb : Algebra.trdeg ℚ (base E) ≤ 1 := by
    have hadd : Algebra.trdeg ℚ (adjoin ℚ {t}) ≤ 1 := by
      rw [← trdeg_add_eq ℚ (Algebra.adjoin ℚ ({t} : Set F)),
        trdeg_eq_zero (R := Algebra.adjoin ℚ {t}), add_zero]
      refine le_trans (le_of_eq (congrArg (fun S : Subalgebra ℚ F => Algebra.trdeg ℚ S)
        (Algebra.adjoin_singleton_eq_range_aeval ℚ t))) ?_
      simpa using (lift_trdeg_le_of_surjective (Polynomial.aeval (R := ℚ) t).rangeRestrict
        (Polynomial.aeval (R := ℚ) t).rangeRestrict_surjective)
    exact (trdeg_le_of_injective (inclusion sub) (inclusion sub).injective).trans hadd
  intro n x
  let y : Fin (n+1) → F := Fin.cons t x
  have hsc' := hsc _ y
  have hy : Set.range y = insert t (Set.range x) := Fin.range_cons t x
  have hdim := add_period_dim E x tn ht
  rw [← hy] at hdim
  let M := (graphField E x).restrictScalars ℚ
  have le : adjoin ℚ (Set.range y ∪ Set.range (E.exp ∘ y)) ≤ M := by
    apply adjoin_le_iff.mpr
    have hsub : Set.range x ∪ Set.range (E.exp ∘ x) ⊆ (M : Set F) :=
      subset_adjoin (base E) _
    rw [Set.range_comp,hy,Set.image_insert_eq,ht,← Set.range_comp]
    rintro z (h | h)
    · rcases h with (rfl | h)
      · exact (graphField E x).algebraMap_mem (⟨z,subset_adjoin ℚ (ker E) ht⟩ : base E)
      exact hsub (Or.inl h)
    · rcases h with (rfl | h)
      · exact M.one_mem
      exact hsub (Or.inr h)
  have hu : Algebra.trdeg ℚ M ≤ 1 + td E x := by
    have he : Algebra.trdeg ℚ (base E) + td E x = Algebra.trdeg ℚ M :=
      trdeg_add_eq ℚ (base E) (A := graphField E x)
    rw [← he]
    exact add_le_add_left hb _
  have h := (trdeg_le_of_injective (inclusion le) (inclusion le).injective).trans hu
  have h' := Cardinal.toNat_le_toNat h (Cardinal.add_lt_aleph0 Cardinal.one_lt_aleph0
    (td_finite E x))
  rw [Cardinal.toNat_add Cardinal.one_lt_aleph0 (td_finite E x), Cardinal.one_toNat] at h'
  have hb' := hdim.trans (hsc'.trans h')
  unfold delta
  omega

theorem standard_SC_non_elementary [IsAlgClosed F] (hk : standardKernel E) (hsc : ordinarySC E) :
    ¬ ∃ T : Set Lang.Sentence,
      ∀ (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (D : ExpMap K),
        SPOK D ↔ ∀ φ ∈ T, Models D φ :=
  no_axiomatization E (standard_SC_SPOK E hk hsc)

end KZ
end

/-! Explicit numerical statements for the canonical complex ultrapower. -/
noncomputable section
namespace KZ
attribute [local instance] upField upChar

lemma exp_ne_zero {F : Type*} [Field F] (E : ExpMap F) (x : F) : E.exp x ≠ 0 := by
  intro h
  have he := E.add x (-x)
  rw [add_neg_cancel, E.zero, h, zero_mul] at he
  exact one_ne_zero he

def cx (d : ℕ) := tuple (↑(Complex.log 2) : Up V₀ ℂ) (index V₀ ℂ) d

theorem complex_deficit (d : ℕ) :
    td (liftExp V₀ cexp) (cx d) ≤ 1 ∧
    ld (liftExp V₀ cexp) (cx d) = d + 1 ∧
    delta (liftExp V₀ cexp) (cx d) ≤ -(d : ℤ) :=
  complex_example.2.2.1.2.2 d

theorem complex_unbounded (bound : ℤ) :
    ∃ d : ℕ, delta (liftExp V₀ cexp) (cx d) < bound := by
  refine ⟨bound.natAbs + 1, ?_⟩
  have h := (complex_deficit (bound.natAbs + 1)).2.2
  omega

end KZ
end
end
