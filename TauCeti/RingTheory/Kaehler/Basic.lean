/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Kaehler.Basic
import TauCeti.Algebra.Module.LinearMap.CompHom
import TauCeti.RingTheory.Derivation.Basic

/-!
# Basic induction and presentation descent for Kähler differentials

Mathlib constructs the module of Kähler differentials `Ω[S⁄R]` together with two structural tools:
`KaehlerDifferential.span_range_derivation` (showing that exact differentials `D R S s` generate
`Ω[S⁄R]` over `S`) and `KaehlerDifferential.quotKerTotalEquiv` (identifying `Ω[S⁄R]` with the
quotient of the free `S`-module `S →₀ S` by `KaehlerDifferential.kerTotal R S`).

This file packages those two facts for downstream constructions of non-`S`-linear operators on
`Ω[S⁄R]` (such as the degree-one exterior differential `s • D t ↦ D s ∧ D t` and Lie derivatives
along derivations of `S`):

* `KaehlerDifferential.inductionOn`: `S`-linear span induction on `Ω[S⁄R]` with cases
  `D R S s`, `s • ω`, and `ω₁ + ω₂`.
* `KaehlerDifferential.liftSemilinear`: the semilinear map induced by a derivation with values in a
  module over another, possibly noncommutative, semiring.
* `KaehlerDifferential.tensorInductionOn`: induction on `M ⊗[S] Ω[S⁄R]` with cases `x ⊗ₜ D R S s`
  and `t + u`.
* `Derivation.liftKaehlerDifferential_zero`: the zero derivation induces the zero linear form on
  `Ω[S⁄R]`.
* `TauCeti.KaehlerDifferential.span_image_D_eq_top_of_adjoin_eq_top`: the differentials of a set
  of `R`-algebra generators of `S` span `Ω[S⁄R]`.
* `TauCeti.KaehlerDifferential.map_eq_zero_of_mem_kerTotal`: proves an additive map on `S →₀ S`
  vanishes on `KaehlerDifferential.kerTotal R S` from vanishing on its three defining relation
  families and closure under `S`-scalar multiplication on
  `ker (Finsupp.linearCombination S (D R S))`.
* `TauCeti.KaehlerDifferential.liftOfKerTotal`: descends any `k`-linear map `(S →₀ S) →ₗ[k] M`
  vanishing on `KaehlerDifferential.kerTotal R S` to a `k`-linear map `Ω[S⁄R] →ₗ[k] M`, over an
  arbitrary commutative base ring `k` with `[Algebra k S]`.
-/

public section

namespace KaehlerDifferential

/-- **Span induction on Kähler differentials**: to prove a predicate on `ω : Ω[S⁄R]`, it suffices to
verify it on exact differentials `D R S s`, and show closure under `S`-scalar multiplication and
addition. -/
@[elab_as_elim]
theorem inductionOn {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {motive : Ω[S⁄R] → Prop} (ω : Ω[S⁄R])
    (D : ∀ s : S, motive (KaehlerDifferential.D R S s))
    (smul : ∀ (s : S) (ω : Ω[S⁄R]), motive ω → motive (s • ω))
    (add : ∀ ω₁ ω₂ : Ω[S⁄R], motive ω₁ → motive ω₂ → motive (ω₁ + ω₂)) :
    motive ω := by
  refine Submodule.span_induction ?_ (by simpa using D 0) (fun _ _ _ _ ↦ add _ _)
    (fun s _ _ ↦ smul s _)
    (KaehlerDifferential.span_range_derivation R S ▸ Submodule.mem_top :
      ω ∈ Submodule.span S (Set.range (KaehlerDifferential.D R S)))
  rintro _ ⟨s, rfl⟩
  exact D s

section LiftSemilinear

variable {R S E Q : Type*} [CommRing R] [CommRing S] [Algebra R S] [Semiring E] [AddCommGroup Q]
  [Module E Q] {g : S →+* E}

private theorem exists_liftSemilinear (d : S →+ Q)
    (d_mul : ∀ s t, d (s * t) = g s • d t + g t • d s)
    (d_algebraMap : ∀ r, d (algebraMap R S r) = 0) :
    ∃ f : Ω[S⁄R] →ₛₗ[g] Q, ∀ s, f (D R S s) = d s := by
  -- Under `Module.compHom Q g`, `s • y = g s • y` definitionally, so `S`-linear is `g`-semilinear.
  let : Module S Q := Module.compHom Q g
  let : Module R Q := Module.compHom Q (algebraMap R S)
  have : IsScalarTower R S Q := .of_compHom R S Q
  let L : Derivation R S Q := (Derivation.mk' d.toIntLinearMap d_mul).ofMapAlgebraMap d_algebraMap
  exact ⟨L.liftKaehlerDifferential.toSemilinearMapOfCompHom (σ := g) fun _ _ ↦ rfl,
    fun s ↦ by
      rw [LinearMap.coe_toSemilinearMapOfCompHom, L.liftKaehlerDifferential_comp_D]
      exact congrFun (Derivation.coe_ofMapAlgebraMap _ d_algebraMap) s⟩

/-- **The universal property of Kähler differentials for semilinear maps.** Let `Q` be a module over
a semiring `E`, not necessarily commutative, and `g : S →+* E` a ring homomorphism. An additive map
`d : S → Q` which is an `R`-derivation for the action of `S` on `Q` through `g` induces a
`g`-semilinear map `Ω[S⁄R] → Q` with `D s ↦ d s`. For `E = S` and the identity this is
`Derivation.liftKaehlerDifferential`. -/
noncomputable def liftSemilinear (d : S →+ Q) (d_mul : ∀ s t, d (s * t) = g s • d t + g t • d s)
    (d_algebraMap : ∀ r, d (algebraMap R S r) = 0) : Ω[S⁄R] →ₛₗ[g] Q :=
  (exists_liftSemilinear d d_mul d_algebraMap).choose

/-- `liftSemilinear d` sends the universal differential `D s` to `d s`. -/
@[simp]
theorem liftSemilinear_D (d : S →+ Q) (d_mul : ∀ s t, d (s * t) = g s • d t + g t • d s)
    (d_algebraMap : ∀ r, d (algebraMap R S r) = 0) (s : S) :
    liftSemilinear d d_mul d_algebraMap (D R S s) = d s :=
  (exists_liftSemilinear d d_mul d_algebraMap).choose_spec s

/-- `liftSemilinear d` is the only semilinear map along `g` with `D s ↦ d s`. -/
theorem liftSemilinear_unique (d : S →+ Q) (d_mul : ∀ s t, d (s * t) = g s • d t + g t • d s)
    (d_algebraMap : ∀ r, d (algebraMap R S r) = 0) {f : Ω[S⁄R] →ₛₗ[g] Q}
    (hD : ∀ s, f (D R S s) = d s) : f = liftSemilinear d d_mul d_algebraMap :=
  LinearMap.ext_on_range (span_range_derivation R S) (by simp [hD])

end LiftSemilinear

open scoped TensorProduct in
/-- To prove a predicate on module-valued one-forms `t : M ⊗[S] Ω[S⁄R]`, it suffices to verify it on
the elements `x ⊗ₜ D R S s` and show closure under addition: scalars move into `M`. -/
@[elab_as_elim]
theorem tensorInductionOn {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommMonoid M] [Module S M] {motive : M ⊗[S] Ω[S⁄R] → Prop} (t : M ⊗[S] Ω[S⁄R])
    (tmul_D : ∀ (x : M) (s : S), motive (x ⊗ₜ[S] KaehlerDifferential.D R S s))
    (add : ∀ t u : M ⊗[S] Ω[S⁄R], motive t → motive u → motive (t + u)) :
    motive t := by
  induction t using TensorProduct.inductionOn with
  | tmul x ω =>
    induction ω using inductionOn generalizing x with
    | D s => exact tmul_D x s
    | smul s ω ih => rw [← TensorProduct.smul_tmul]; exact ih (s • x)
    | add ω₁ ω₂ h₁ h₂ => rw [TensorProduct.tmul_add]; exact add _ _ (h₁ x) (h₂ x)
  | add t u ht hu => exact add t u ht hu

end KaehlerDifferential

namespace Derivation

/-- The zero derivation induces the zero linear form on `Ω[S⁄R]`. -/
@[simp]
theorem liftKaehlerDifferential_zero {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M] :
    (0 : Derivation R S M).liftKaehlerDifferential = 0 :=
  liftKaehlerDifferential_unique _ _ <| by
    rw [liftKaehlerDifferential_comp]
    ext
    simp

end Derivation

namespace TauCeti.KaehlerDifferential

/-- If `s` generates `S` as an `R`-algebra, then the differentials of the elements of `s` span
`Ω[S⁄R]` as an `S`-module. This extracts the argument inside the proof of Mathlib's
`KaehlerDifferential.finite`. -/
theorem span_image_D_eq_top_of_adjoin_eq_top {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] {s : Set S} (hs : Algebra.adjoin R s = ⊤) :
    Submodule.span S (_root_.KaehlerDifferential.D R S '' s) = ⊤ := by
  rw [eq_top_iff, ← _root_.KaehlerDifferential.span_range_derivation, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  induction (hs ▸ Algebra.mem_top : x ∈ Algebra.adjoin R s) using Algebra.adjoin_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | algebraMap r => simp
  | add x y _ _ hx hy => rw [SetLike.mem_coe, map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy =>
    rw [SetLike.mem_coe, Derivation.leibniz]
    exact add_mem (Submodule.smul_mem _ _ hy) (Submodule.smul_mem _ _ hx)

/-- **Generator criterion for vanishing on `KaehlerDifferential.kerTotal R S`**: an additive map
`f : (S →₀ S) → M` vanishes on `KaehlerDifferential.kerTotal R S` if it annihilates the three
defining relation families (additivity, Leibniz rule, and `R`-scalars) and preserves vanishing under
`S`-scalar multiplication on `ker (Finsupp.linearCombination S (D R S))`. -/
theorem map_eq_zero_of_mem_kerTotal {R S M F : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommMonoid M] [FunLike F (S →₀ S) M] [AddMonoidHomClass F (S →₀ S) M] (f : F)
    (hadd : ∀ x y : S,
      f (Finsupp.single x 1 + Finsupp.single y 1 - Finsupp.single (x + y) 1) = 0)
    (hmul : ∀ x y : S,
      f (Finsupp.single y x + Finsupp.single x y - Finsupp.single (x * y) 1) = 0)
    (hconst : ∀ r : R, f (Finsupp.single (algebraMap R S r) 1) = 0)
    (hsmul : ∀ (s : S) (v : S →₀ S),
      Finsupp.linearCombination S (_root_.KaehlerDifferential.D R S) v = 0 →
        f v = 0 → f (s • v) = 0)
    {v : S →₀ S} (hv : v ∈ _root_.KaehlerDifferential.kerTotal R S) : f v = 0 := by
  rw [_root_.KaehlerDifferential.kerTotal] at hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    rcases hv with (⟨⟨x, y⟩, rfl⟩ | ⟨⟨x, y⟩, rfl⟩) | ⟨r, rfl⟩
    · exact hadd x y
    · exact hmul x y
    · exact hconst r
  | zero => exact map_zero f
  | add _ _ _ _ ih₁ ih₂ => rw [map_add, ih₁, ih₂, add_zero]
  | smul s v hv ih =>
    have hker : Finsupp.linearCombination S (_root_.KaehlerDifferential.D R S) v = 0 := by
      rwa [← LinearMap.mem_ker, _root_.KaehlerDifferential.kerTotal_eq]
    exact hsmul s v hker ih

variable {k S M : Type*} (R : Type*) [CommRing k] [CommRing R] [CommRing S]
  [Algebra k S] [Algebra R S] [AddCommGroup M] [Module k M]

/-- **Presentation descent for `Ω[S⁄R]`**: any `k`-linear map `f : (S →₀ S) →ₗ[k] M` that vanishes
on `KaehlerDifferential.kerTotal R S` descends along `Finsupp.linearCombination S (D R S)` to a
`k`-linear map `Ω[S⁄R] →ₗ[k] M`. -/
noncomputable def liftOfKerTotal (f : (S →₀ S) →ₗ[k] M)
    (hf : ∀ v ∈ _root_.KaehlerDifferential.kerTotal R S, f v = 0) : Ω[S⁄R] →ₗ[k] M :=
  (((_root_.KaehlerDifferential.kerTotal R S).restrictScalars k).liftQ f
    fun v hv ↦ hf v ((Submodule.restrictScalars_mem k _ v).mp hv)).comp
    ((Submodule.Quotient.restrictScalarsEquiv k
        (_root_.KaehlerDifferential.kerTotal R S)).symm.toLinearMap.comp
      ((_root_.KaehlerDifferential.quotKerTotalEquiv R S).symm.toLinearMap.restrictScalars k))

variable {R}

/-- Evaluating `liftOfKerTotal` on a formal `S`-linear combination of exact differentials recovers
`f`. -/
@[simp]
theorem liftOfKerTotal_linearCombination (f : (S →₀ S) →ₗ[k] M)
    (hf : ∀ v ∈ _root_.KaehlerDifferential.kerTotal R S, f v = 0) (w : S →₀ S) :
    liftOfKerTotal R f hf
        (Finsupp.linearCombination S (_root_.KaehlerDifferential.D R S) w) = f w := by
  have hw : (_root_.KaehlerDifferential.quotKerTotalEquiv R S).symm
      (Finsupp.linearCombination S (_root_.KaehlerDifferential.D R S) w) =
      Submodule.Quotient.mk w := by
    rw [_root_.KaehlerDifferential.quotKerTotalEquiv_symm_apply]
    exact congr($(_root_.KaehlerDifferential.derivationQuotKerTotal_lift_comp_linearCombination R S)
      w)
  simp only [liftOfKerTotal, LinearMap.comp_apply, LinearMap.coe_restrictScalars,
    LinearEquiv.coe_toLinearMap, hw, Submodule.Quotient.restrictScalarsEquiv_symm_mk]
  exact Submodule.liftQ_apply _ _ w

/-- Evaluating `liftOfKerTotal` on `c • D R S s` gives `f (Finsupp.single s c)`. -/
@[simp]
theorem liftOfKerTotal_smul_D (f : (S →₀ S) →ₗ[k] M)
    (hf : ∀ v ∈ _root_.KaehlerDifferential.kerTotal R S, f v = 0) (c s : S) :
    liftOfKerTotal R f hf (c • _root_.KaehlerDifferential.D R S s) = f (Finsupp.single s c) := by
  rw [← Finsupp.linearCombination_single, liftOfKerTotal_linearCombination]

/-- Evaluating `liftOfKerTotal` on `D R S s` gives `f (Finsupp.single s 1)`. -/
@[simp]
theorem liftOfKerTotal_D (f : (S →₀ S) →ₗ[k] M)
    (hf : ∀ v ∈ _root_.KaehlerDifferential.kerTotal R S, f v = 0) (s : S) :
    liftOfKerTotal R f hf (_root_.KaehlerDifferential.D R S s) = f (Finsupp.single s 1) := by
  rw [← one_smul S (_root_.KaehlerDifferential.D R S s), liftOfKerTotal_smul_D]

/-- `liftOfKerTotal R f hf` is uniquely determined by its values on additive generators
`c • D R S s`. -/
theorem liftOfKerTotal_unique (f : (S →₀ S) →ₗ[k] M)
    (hf : ∀ v ∈ _root_.KaehlerDifferential.kerTotal R S, f v = 0)
    {g : Ω[S⁄R] →ₗ[k] M}
    (hg : ∀ c s : S, g (c • _root_.KaehlerDifferential.D R S s) = f (Finsupp.single s c)) :
    g = liftOfKerTotal R f hf := by
  refine LinearMap.ext fun ω ↦ ?_
  obtain ⟨w, rfl⟩ := _root_.KaehlerDifferential.linearCombination_surjective R S ω
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add w₁ w₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | single s c => rw [Finsupp.linearCombination_single, hg, liftOfKerTotal_smul_D]

end TauCeti.KaehlerDifferential
