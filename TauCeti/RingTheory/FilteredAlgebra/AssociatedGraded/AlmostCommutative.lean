/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SymmetricAlgebra.Homogeneous
public import TauCeti.RingTheory.FilteredAlgebra.AssociatedGraded.Map

/-!
# Associated graded algebras of almost commutative filtrations

Let `B` be an algebra over a commutative ring `R` with a multiplicative filtration `F` indexed by
`ℤ`, and let `φ : A →ₐ[R] B` be an algebra map from a commutative algebra `A` into the step of index
`0`. The filtration is *almost commutative* if the commutator of elements of the steps of indices
`p` and `q` lies in the step of index `p + q - 1`. The associated graded algebra `gr^F B` is then
commutative, and it is an `A`-algebra through the symbols of degree `0` of the elements `φ a`,
although `B` itself is in general not an `A`-algebra.

Examples are the enveloping algebra of a Lie–Rinehart algebra, filtered by the number of factors
from the Lie algebra, and the differential operators on a commutative algebra, filtered by the
order.

## Main definitions and results

* `TauCeti.laurentCoeffSubalgebra.AssociatedGraded.forall_mul_comm_iff`: the associated graded
  algebra is commutative exactly when commutators lose one degree.
* `TauCeti.IsAlmostCommutative F φ`: the filtration `F` is almost commutative over `φ`.
* `TauCeti.IsAlmostCommutative.AssociatedGraded`: the associated graded algebra, a commutative
  `A`-algebra.
* `TauCeti.IsAlmostCommutative.symbol`: the symbol of degree `p` of an element of the step of index
  `p`.
* `TauCeti.IsAlmostCommutative.gradedPiece`: the symbols of degree `p`, which grade the associated
  graded algebra over `A`.
* `TauCeti.IsAlmostCommutative.map`: functoriality for filtration-preserving algebra maps, with
  criteria for injectivity and surjectivity.

## Implementation notes

The associated graded algebra is `TauCeti.laurentCoeffSubalgebra.AssociatedGraded` under a new name
that carries the `A`-algebra structure. For `A = R` that structure is not definitionally the
`R`-algebra structure of the quotient of the Rees algebra, so the latter is only available through
`TauCeti.IsAlmostCommutative.equivRees`.
-/

public section

noncomputable section

namespace TauCeti

variable {R A B : Type*} [CommRing R] [CommSemiring A] [Algebra R A] [Ring B] [Algebra R B]

/-- The associated graded algebra is commutative exactly when commutators lose one degree. -/
theorem laurentCoeffSubalgebra.AssociatedGraded.forall_mul_comm_iff {F : ℤ → Submodule R B}
    [SetLike.GradedMonoid F] (h1 : (1 : B) ∈ F 1) :
    (∀ x y : laurentCoeffSubalgebra.AssociatedGraded F h1, x * y = y * x) ↔
      ∀ p q, ∀ a ∈ F p, ∀ b ∈ F q, a * b - b * a ∈ F (p + q - 1) := by
  have key {p q : ℤ} (a : F p) (b : F q) :
      laurentCoeffSubalgebra.symbol F h1 p a * laurentCoeffSubalgebra.symbol F h1 q b =
        laurentCoeffSubalgebra.symbol F h1 q b * laurentCoeffSubalgebra.symbol F h1 p a ↔
          (a * b - b * a : B) ∈ F (p + q - 1) := by
    have hba : (b * a : B) ∈ F (p + q) :=
      add_comm q p ▸ SetLike.mul_mem_graded b.property a.property
    rw [laurentCoeffSubalgebra.symbol_mul_symbol, laurentCoeffSubalgebra.symbol_mul_symbol,
      laurentCoeffSubalgebra.symbol_congr (add_comm q p) (b := ⟨_, hba⟩) rfl,
      laurentCoeffSubalgebra.symbol_eq_symbol_iff]
  refine ⟨fun h p q a ha b hb ↦ (key ⟨a, ha⟩ ⟨b, hb⟩).1 (h _ _), fun h x y ↦ ?_⟩
  induction x using laurentCoeffSubalgebra.AssociatedGraded.induction with
  | add x x' hx hx' => rw [add_mul, mul_add, hx, hx']
  | symbol p a =>
    induction y using laurentCoeffSubalgebra.AssociatedGraded.induction with
    | add y y' hy hy' => rw [add_mul, mul_add, hy, hy']
    | symbol q b => exact (key a b).2 (h p q a a.property b b.property)

/-- A family `F` of submodules of an `R`-algebra `B` indexed by `ℤ`, typically an increasing
multiplicative filtration, is *almost commutative* over an algebra map `φ : A →ₐ[R] B` if `φ` takes
values in the step of index `0` and commutators lose one degree. The unit is required to lie in the
step of index `1`, as in the construction of the associated graded algebra. -/
structure IsAlmostCommutative (F : ℤ → Submodule R B) (φ : A →ₐ[R] B) : Prop where
  /-- The unit lies in the step of index `1`. -/
  one_mem_one : (1 : B) ∈ F 1
  /-- The values of `φ` lie in the step of index `0`. -/
  map_mem_zero (a : A) : φ a ∈ F 0
  /-- Commutators lose one degree. -/
  mul_sub_mul_mem {p q : ℤ} {v w : B} (hv : v ∈ F p) (hw : w ∈ F q) :
    v * w - w * v ∈ F (p + q - 1)

namespace IsAlmostCommutative

variable {F : ℤ → Submodule R B} [SetLike.GradedMonoid F] {φ : A →ₐ[R] B}

/-- Left multiplication by a value of `φ` preserves the steps of the filtration. -/
theorem map_mul_mem (h : IsAlmostCommutative F φ) (a : A) {p : ℤ} {v : B} (hv : v ∈ F p) :
    φ a * v ∈ F p := by
  simpa using SetLike.mul_mem_graded (h.map_mem_zero a) hv

variable (h : IsAlmostCommutative F φ)

/-- The associated graded algebra of an almost commutative filtration, a commutative
`A`-algebra. -/
def AssociatedGraded (h : IsAlmostCommutative F φ) : Type _ :=
  laurentCoeffSubalgebra.AssociatedGraded F h.one_mem_one

instance : Ring h.AssociatedGraded :=
  inferInstanceAs (Ring (laurentCoeffSubalgebra.AssociatedGraded F h.one_mem_one))

/-- The associated graded algebra is, as a ring, the one constructed from the Rees algebra of the
filtration. -/
def equivRees : h.AssociatedGraded ≃+* laurentCoeffSubalgebra.AssociatedGraded F h.one_mem_one :=
  RingEquiv.refl _

instance : CommRing h.AssociatedGraded where
  mul_comm u v := h.equivRees.injective <| by
    rw [map_mul, map_mul]
    exact (laurentCoeffSubalgebra.AssociatedGraded.forall_mul_comm_iff _).2
      (fun _ _ _ hv _ hw ↦ h.mul_sub_mul_mem hv hw) _ _

/-! ### Symbols -/

/-- The symbol of degree `p` of an element of the step of index `p` of the filtration. -/
def symbol (p : ℤ) : F p →+ h.AssociatedGraded :=
  h.equivRees.symm.toAddMonoidHom.comp
    (laurentCoeffSubalgebra.symbol F h.one_mem_one p).toAddMonoidHom

@[simp]
theorem equivRees_symbol (p : ℤ) (v : F p) :
    h.equivRees (h.symbol p v) = laurentCoeffSubalgebra.symbol F h.one_mem_one p v :=
  (rfl)

@[simp]
theorem equivRees_symm_symbol (p : ℤ) (v : F p) :
    h.equivRees.symm (laurentCoeffSubalgebra.symbol F h.one_mem_one p v) = h.symbol p v := by
  rw [RingEquiv.symm_apply_eq, equivRees_symbol]

variable {h}

/-- The symbol of degree `p` vanishes exactly on the step of index `p - 1`. -/
theorem symbol_eq_zero_iff {p : ℤ} (v : F p) : h.symbol p v = 0 ↔ (v : B) ∈ F (p - 1) := by
  rw [← map_eq_zero_iff _ h.equivRees.injective, equivRees_symbol,
    laurentCoeffSubalgebra.symbol_eq_zero_iff]

/-- Two symbols of degree `p` agree exactly when their representatives agree modulo the step of
index `p - 1`. -/
theorem symbol_eq_symbol_iff {p : ℤ} (v w : F p) :
    h.symbol p v = h.symbol p w ↔ (v : B) - w ∈ F (p - 1) := by
  rw [← sub_eq_zero, ← map_sub, symbol_eq_zero_iff, Submodule.coe_sub]

/-- Two symbols agree if their degrees and their representatives do. -/
theorem symbol_congr {p q : ℤ} (hpq : p = q) {v : F p} {w : F q} (hvw : (v : B) = w) :
    h.symbol p v = h.symbol q w :=
  h.equivRees.injective <| by simpa using laurentCoeffSubalgebra.symbol_congr hpq hvw

/-- **Symbols are multiplicative**: they multiply by multiplying representatives and adding
degrees. -/
@[simp]
theorem symbol_mul_symbol {p q : ℤ} (v : F p) (w : F q) :
    h.symbol p v * h.symbol q w =
      h.symbol (p + q) ⟨v * w, SetLike.mul_mem_graded v.property w.property⟩ :=
  h.equivRees.injective <| by simp

/-- The symbol of degree `0` of `1` is the unit. -/
@[simp]
theorem symbol_zero_one : h.symbol 0 ⟨1, SetLike.GradedOne.one_mem⟩ = 1 :=
  h.equivRees.injective <| by simp

/-- The product of the symbols of finitely many elements is the symbol of their product, in the sum
of the degrees. -/
theorem prod_map_symbol {ι : Type*} (l : List ι) (d : ι → ℤ) (v : ∀ i, F (d i)) :
    (l.map fun i ↦ h.symbol (d i) (v i)).prod =
      h.symbol (l.map d).sum ⟨(l.map fun i ↦ (v i : B)).prod,
        SetLike.list_prod_map_mem_graded l d _ fun i _ ↦ (v i).property⟩ := by
  induction l with
  | nil =>
    rw [List.map_nil, List.prod_nil, ← symbol_zero_one (h := h)]
    exact symbol_congr (by simp) (by simp)
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, ih, symbol_mul_symbol]
    exact symbol_congr (by simp) (by simp)

/-- The structure map of the `A`-algebra `gr^F B` sends `a : A` to the symbol of degree `0` of
`φ a`. -/
instance : Algebra A h.AssociatedGraded :=
  RingHom.toAlgebra
    { toFun a := h.symbol 0 ⟨φ a, h.map_mem_zero a⟩
      map_one' := by simp
      map_mul' a b := by simp
      map_zero' := (symbol_eq_zero_iff _).2 (by simp)
      map_add' a b := by simp [← map_add] }

theorem algebraMap_associatedGraded_apply (a : A) :
    algebraMap A h.AssociatedGraded a = h.symbol 0 ⟨φ a, h.map_mem_zero a⟩ :=
  (rfl)

/-- The scalars of `R`, acting through `A`, are those of the quotient of the Rees algebra. -/
@[simp]
theorem equivRees_algebraMap_algebraMap (r : R) :
    h.equivRees (algebraMap A _ (algebraMap R A r)) = algebraMap R _ r := by
  have hr : (⟨φ (algebraMap R A r), h.map_mem_zero _⟩ : F 0) = r • ⟨1, SetLike.GradedOne.one_mem⟩ :=
    Subtype.ext (by simp [Algebra.algebraMap_eq_smul_one])
  rw [algebraMap_associatedGraded_apply, equivRees_symbol, hr, map_smul,
    laurentCoeffSubalgebra.symbol_zero_one, ← Algebra.algebraMap_eq_smul_one]

@[simp]
theorem equivRees_symm_algebraMap (r : R) :
    h.equivRees.symm (algebraMap R _ r) = algebraMap A _ (algebraMap R A r) := by
  rw [RingEquiv.symm_apply_eq, equivRees_algebraMap_algebraMap]

/-- The scalar multiplication of `A` on symbols is left multiplication by the values of `φ` on
representatives. -/
theorem smul_symbol (a : A) {p : ℤ} (v : F p) :
    a • h.symbol p v = h.symbol p ⟨φ a * v, h.map_mul_mem a v.property⟩ := by
  rw [Algebra.smul_def, algebraMap_associatedGraded_apply, symbol_mul_symbol]
  exact symbol_congr (zero_add p) rfl

/-- The scalars of `R` act on symbols through `A`. -/
theorem symbol_smul (r : R) {p : ℤ} (v : F p) :
    h.symbol p (r • v) = algebraMap R A r • h.symbol p v := by
  rw [smul_symbol]
  exact symbol_congr rfl (by simp [Algebra.smul_def])

/-- Induction on the associated graded algebra: its elements are the sums of symbols. -/
@[elab_as_elim]
theorem AssociatedGraded.induction {motive : h.AssociatedGraded → Prop}
    (symbol : ∀ p v, motive (h.symbol p v))
    (add : ∀ u v, motive u → motive v → motive (u + v)) (u : h.AssociatedGraded) : motive u := by
  rw [← h.equivRees.symm_apply_apply u]
  induction h.equivRees u using laurentCoeffSubalgebra.AssociatedGraded.induction with
  | symbol p v => exact h.equivRees_symm_symbol p v ▸ symbol p v
  | add v w hv hw => exact map_add h.equivRees.symm v w ▸ add _ _ hv hw

/-! ### The grading -/

variable (h) in
/-- The homogeneous part of degree `p` of the associated graded algebra: the symbols of
degree `p`. -/
def gradedPiece (p : ℤ) : Submodule A h.AssociatedGraded where
  toAddSubmonoid := AddMonoidHom.mrange (h.symbol p)
  smul_mem' := by
    rintro a _ ⟨v, rfl⟩
    exact ⟨_, (smul_symbol a v).symm⟩

/-- The homogeneous elements of degree `p` are the symbols of degree `p`. -/
theorem mem_gradedPiece_iff {p : ℤ} {u : h.AssociatedGraded} :
    u ∈ h.gradedPiece p ↔ ∃ v, h.symbol p v = u :=
  Iff.rfl

/-- A symbol of degree `p` is homogeneous of degree `p`. -/
@[simp]
theorem symbol_mem_gradedPiece (p : ℤ) (v : F p) : h.symbol p v ∈ h.gradedPiece p :=
  mem_gradedPiece_iff.2 ⟨v, rfl⟩

/-- The homogeneous part of degree `p` vanishes if the step of index `p` does. -/
theorem gradedPiece_eq_bot {p : ℤ} (hp : F p = ⊥) : h.gradedPiece p = ⊥ := by
  refine eq_bot_iff.2 fun u hu ↦ ?_
  obtain ⟨v, rfl⟩ := mem_gradedPiece_iff.1 hu
  rw [Submodule.mem_bot, symbol_eq_zero_iff]
  exact hp.trans_le bot_le v.property

instance : SetLike.GradedMonoid h.gradedPiece where
  one_mem := symbol_zero_one (h := h) ▸ symbol_mem_gradedPiece 0 _
  mul_mem p q u v hu hv := by
    obtain ⟨u, rfl⟩ := mem_gradedPiece_iff.1 hu
    obtain ⟨v, rfl⟩ := mem_gradedPiece_iff.1 hv
    rw [symbol_mul_symbol]
    exact symbol_mem_gradedPiece _ _

variable (h) in
/-- The associated graded algebra is the direct sum of its homogeneous parts. -/
theorem isInternal_gradedPiece : DirectSum.IsInternal h.gradedPiece := by
  refine DirectSum.isInternal_comap (laurentCoeffSubalgebra.gradedPiece F h.one_mem_one) _
    h.equivRees h.equivRees.injective (fun p u ↦ ?_) fun _ _ ↦ h.equivRees.surjective _
  simp only [mem_gradedPiece_iff, laurentCoeffSubalgebra.mem_gradedPiece_iff,
    ← equivRees_symbol h, EmbeddingLike.apply_eq_iff_eq]

instance : GradedAlgebra h.gradedPiece :=
  (isInternal_gradedPiece h).gradedAlgebra

/-- A map from a symmetric algebra which sends the generators to symbols of degree `1` sends forms
of degree `n` to symbols of degree `n`. -/
theorem apply_mem_gradedPiece_of_mem_homogeneousSubmodule {M : Type*} [AddCommMonoid M] [Module A M]
    {g : SymmetricAlgebra A M →ₐ[A] h.AssociatedGraded}
    (hg : ∀ x, g (SymmetricAlgebra.ι A M x) ∈ h.gradedPiece 1) {n : ℕ} {s : SymmetricAlgebra A M}
    (hs : s ∈ SymmetricAlgebra.homogeneousSubmodule A M n) : g s ∈ h.gradedPiece n := by
  rw [SymmetricAlgebra.homogeneousSubmodule_eq_span] at hs
  refine (Submodule.span_le (p := (h.gradedPiece n).comap g.toLinearMap)).2 ?_ hs
  rintro _ ⟨l, rfl, rfl⟩
  simpa [map_list_prod, Function.comp_def] using
    SetLike.list_prod_map_mem_graded (A := h.gradedPiece) l (fun _ ↦ 1) _ fun x _ ↦ hg x

/-! ### Functoriality -/

section Map

variable {A' B' A'' B'' : Type*} [CommSemiring A'] [Algebra R A'] [Ring B'] [Algebra R B']
  [CommSemiring A''] [Algebra R A''] [Ring B''] [Algebra R B'']
  {F' : ℤ → Submodule R B'} [SetLike.GradedMonoid F'] {φ' : A' →ₐ[R] B'}
  {F'' : ℤ → Submodule R B''} [SetLike.GradedMonoid F''] {φ'' : A'' →ₐ[R] B''}
  (h) (h' : IsAlmostCommutative F' φ') (h'' : IsAlmostCommutative F'' φ'')
  (f : B →ₐ[R] B') (hf : ∀ p, ∀ v ∈ F p, f v ∈ F' p)

/-- The map of associated graded algebras induced by a filtration-preserving algebra map. -/
def map : h.AssociatedGraded →+* h'.AssociatedGraded :=
  (h'.equivRees.symm : _ →+* h'.AssociatedGraded).comp <|
    (f.mapAssociatedGraded hf h.one_mem_one h'.one_mem_one).toRingHom.comp
      (h.equivRees : h.AssociatedGraded →+* _)

/-- The induced map is the one of the quotients of the Rees algebras. -/
theorem coe_map : ⇑(h.map h' f hf) = h'.equivRees.symm ∘
    f.mapAssociatedGraded hf h.one_mem_one h'.one_mem_one ∘ h.equivRees :=
  (rfl)

/-- The induced map sends the symbol of `v` to the symbol of `f v`. -/
@[simp]
theorem map_symbol (p : ℤ) (v : F p) :
    h.map h' f hf (h.symbol p v) = h'.symbol p ⟨f v, hf p v v.property⟩ := by
  simp [coe_map]

/-- If `f` restricts to `τ` on scalars, so does the induced map. -/
theorem map_algebraMap {τ : A → A'} (hτ : ∀ a, f (φ a) = φ' (τ a)) (a : A) :
    h.map h' f hf (algebraMap A _ a) = algebraMap A' _ (τ a) := by
  simp [algebraMap_associatedGraded_apply, hτ]

/-- The induced map preserves degrees. -/
theorem map_mem_gradedPiece {p : ℤ} {u : h.AssociatedGraded} (hu : u ∈ h.gradedPiece p) :
    h.map h' f hf u ∈ h'.gradedPiece p := by
  obtain ⟨v, rfl⟩ := mem_gradedPiece_iff.1 hu
  rw [map_symbol]
  exact symbol_mem_gradedPiece p _

/-- The identity induces the identity of the associated graded algebra. -/
@[simp]
theorem map_id : h.map h (.id R B) (by simp) = RingHom.id _ :=
  RingHom.ext fun u ↦ by rw [coe_map, AlgHom.mapAssociatedGraded_id]; simp

/-- The map induced by a composite is the composite of the induced maps. -/
theorem map_comp (g : B' →ₐ[R] B'') (hg : ∀ p, ∀ v ∈ F' p, g v ∈ F'' p) :
    h.map h'' (g.comp f) (fun p v hv ↦ by simpa using hg p _ (hf p v hv)) =
      (h'.map h'' g hg).comp (h.map h' f hf) :=
  RingHom.ext fun u ↦ by
    rw [coe_map, AlgHom.mapAssociatedGraded_comp f hf _ h'.one_mem_one _ g hg]
    simp [coe_map]

/-- The induced map is injective exactly when an element of a step of the filtration whose image
lies one step lower already lies one step lower. -/
theorem map_injective_iff :
    Function.Injective (h.map h' f hf) ↔
      ∀ p, ∀ v ∈ F p, f v ∈ F' (p - 1) → v ∈ F (p - 1) := by
  rw [← f.mapAssociatedGraded_injective_iff hf h.one_mem_one h'.one_mem_one,
    coe_map, EquivLike.comp_injective]
  exact EquivLike.injective_comp h.equivRees _

/-- The induced map is surjective if every step of the target filtration is the image of the
corresponding step modulo the previous one. -/
theorem map_surjective
    (hsurj : ∀ p, F' p ≤ (F p).map f.toLinearMap ⊔ F' (p - 1)) :
    Function.Surjective (h.map h' f hf) := by
  rw [coe_map, EquivLike.comp_surjective]
  exact (f.mapAssociatedGraded_surjective hf _ _ hsurj).comp h.equivRees.surjective

end Map

end IsAlmostCommutative

end TauCeti
