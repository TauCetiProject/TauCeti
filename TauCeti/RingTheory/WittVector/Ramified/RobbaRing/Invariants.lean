/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.FixedVectors.Basic
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Twist
public import TauCeti.RingTheory.WittVector.Ramified.RobbaRing.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import TauCeti.Algebra.Category.FrobeniusModuleCat.Matrix.Basic
import TauCeti.Analysis.Normed.Group.Seminorm
import TauCeti.Analysis.Normed.Module.Localization
import TauCeti.Analysis.Normed.Ring.UnitBall
import TauCeti.Data.Matrix.Mul
import TauCeti.RingTheory.WittVector.Ramified.RobbaRing.PuncturedDisc.NormEquivalence
import TauCeti.Topology.MetricSpace.Ultra.Completion
import Mathlib.Topology.MetricSpace.Ultra.Pi

/-!
# The topology of twisted Frobenius invariants over the relative Robba ring

Let `ℛ` be the relative Robba ring of an `O`-algebra `A` in which `π = 0`, with its Frobenius `φ`,
and let `M` be a finite projective Frobenius module over `ℛ`. For an integer `n`, the *twisted
invariants* of `M` are the vectors `Γ_n(M) = ker (F - πⁿ)`. They are a module over every commutative
ring `K` with a map to `ℛ` whose image is fixed by `φ`, for instance over `O` and, for the canonical
map, over `E = O[1/π]` (`TauCeti.RamifiedWittVector.ExtendedRobbaRing.frobeniusEquiv_awayLift`).
This file gives `Γ_n(M)` its canonical topology. If `E` is a normed field with `‖a‖ ≤ 1` for `a` in
`O` and `‖π‖ < 1`, then `Γ_n(M)` is a Banach space over `E`.

The vectors in `Γ_n(M)` are the vectors fixed by the Frobenius of the twist of `M` by `π⁻ⁿ`, so it
suffices to treat the fixed vectors `M^{F = 1}`. Write `M` as a direct summand of `ℛ^κ`. The
coordinate vector `y` of a fixed vector of `M` satisfies `y = U φ(y)` and `φ(y) = V y`, where `U`
and `V` are the matrices of the Frobenius and, up to a twist, of its inverse. They are defined on a
punctured disc with exponents in `(0, r]`. By the second equation the coordinates of all fixed
vectors extend to the disc with exponents in `(0, q r]`, and the first equation describes a closed
subgroup of the vectors of functions on this disc. On this subgroup the norms for all annuli are
equivalent, by `TauCeti.RamifiedWittVector.exists_forall_norm_puncturedDiscToInterval_le`. So
restriction to one annulus is a closed embedding of the subgroup, by
`Topology.IsClosedEmbedding.puncturedDiscToInterval_comp`.

The constants in the equivalences of norms depend on `n`.

## Main definitions

* `TauCeti.RamifiedWittVector.instTopologicalSpaceFixedVectors`: the canonical topology on the fixed
  vectors of a finite projective Frobenius module over `ℛ`.
* `TauCeti.RamifiedWittVector.twistedInvariants`: the module `Γ_n(M)`, with its inclusion
  `TauCeti.RamifiedWittVector.twistedInvariantsι` in `M` and its universal property
  `TauCeti.RamifiedWittVector.twistedInvariantsLift`.
* `TauCeti.RamifiedWittVector.twistedInvariantsFunctor`: the functor `M ↦ Γ_n(M)`.

## Main results

* `TauCeti.RamifiedWittVector.exists_isClosedEmbedding_fixedVectors`: in every presentation of `M`
  and for every sufficiently small annulus, restriction to the annulus is a closed embedding of the
  fixed vectors into a finite power of a Banach ring. So the topology does not depend on the
  presentation and on the annulus.
* `TauCeti.RamifiedWittVector.exists_forall_norm_fixedVectors_le`: the coordinates of all fixed
  vectors in two presentations are defined on a common punctured disc, and for any two annuli in
  this disc the norm of the second coordinates on one annulus is at most a constant multiple of the
  norm of the first coordinates on the other.
* `LinearMap.continuous_of_fixedVectorsι_apply_eq`: maps of fixed vectors induced by `ℛ`-linear maps
  are continuous.
* `TauCeti.RamifiedWittVector.exists_nonarchAddGroupNorm_fixedVectors`: the topology is defined by a
  complete ultrametric norm that is homogeneous over `E = O[1/π]`, if `E` is a normed field with
  `‖a‖ ≤ 1` for `a` in `O` and `‖π‖ < 1`, acting through the canonical map to `ℛ`. By
  `TauCeti.RamifiedWittVector.exists_nonarchAddGroupNorm_fixedVectors_eq_norm_rpow`, a power of the
  norm on any annulus that defines the topology is such a norm.
* `TauCeti.RamifiedWittVector.mem_range_twistedInvariantsι_iff`: the image of `Γ_n(M)` in `M` is the
  eigenspace of the Frobenius for `πⁿ`.
* `TauCeti.RamifiedWittVector.continuous_twistedInvariantsFunctor_map`: morphisms of Frobenius
  modules act continuously on `Γ_n`.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Lemma 6.3.17.
-/

public section

noncomputable section

namespace TauCeti.RamifiedWittVector

open CategoryTheory IsLocalRing Set Filter Topology Matrix FrobeniusModuleCat Module
open scoped Matrix.Norms.Elementwise
open ExtendedRobbaRing (of of_injective of_comp_puncturedDiscRestrict_comp
  frobeniusEquiv_comp_of_comp)

universe v u

variable {O : Type*} [CommRing O] [IsLocalRing O] {π : O} {A : Type u}
  [Finite (ResidueField O)] [Fact (maximalIdeal O = Ideal.span {π})]
  [Fact (π ∈ nonZeroDivisors O)] [CommRing A] [Algebra O A]
  {F : Type*} [FunLike F A ℝ] [RingSeminormClass F A ℝ] {f : F} {c : ℝ}
  {hpow : IsPowMul f} {hπ : algebraMap O A π = 0} {hc : c ∈ Set.Ioo 0 1}

local notation "q" => Nat.card (ResidueField O)

/-- The ring of functions on the punctured disc. -/
local notation "D" => PuncturedPeriodDiscRing hpow hπ hc

/-- The relative Robba ring. -/
local notation "ℛ" => ExtendedRobbaRing hpow hπ hc

/-- The Frobenius of the relative Robba ring. -/
local notation "φ" =>
  (RingHomClass.toRingHom (ExtendedRobbaRing.frobeniusEquiv hpow hπ hc) : ℛ →+* ℛ)

variable {K : Type v} [CommRing K] (e : K →+* ExtendedRobbaRing hpow hπ hc)
  (he : ∀ a, RingHomClass.toRingHom (ExtendedRobbaRing.frobeniusEquiv hpow hπ hc) (e a) = e a)

variable {κ κ' : Type*} [Fintype κ]

/-! ### Coordinates of fixed vectors -/

/-- The coordinates of the Frobenius-fixed vectors of `M` for a linear map `i : M → ℛ^κ`, as
functions on a common punctured disc, with the matrices of the Frobenius and its inverse. -/
private structure Coordinates (M : FrobeniusModuleCat φ) (i : M.carrier →ₗ[ℛ] (κ → ℛ)) where
  /-- The matrices are defined on the punctured disc with exponents in `(0, r]`. -/
  r : ℝ
  hr : 0 < r
  hr' : r ≤ q * r
  /-- The matrix of the Frobenius. -/
  U : Matrix κ κ (D r)
  /-- The Frobenius twist of the matrix of the inverse of the Frobenius. -/
  V : Matrix κ κ (D r)
  /-- The coordinates are defined on the larger disc with exponents in `(0, q r]`. -/
  y : (fixedVectors e he).obj M →+ (κ → D (q * r))
  of_y : ∀ x, of hpow hπ hc (hr.trans_le hr') ∘ y x = i (M.fixedVectorsι e he x)
  hU : ∀ x, puncturedDiscRestrict hpow hπ hc hr' ∘ y x =
    U *ᵥ (puncturedDiscFrobenius hpow hπ hc r ∘ y x)
  hV : ∀ x, puncturedDiscFrobenius hpow hπ hc r ∘ y x =
    V *ᵥ (puncturedDiscRestrict hpow hπ hc hr' ∘ y x)
  isClosed_range : IsClosed (Set.range y)

section Coordinates

variable {M : FrobeniusModuleCat
    (RingHomClass.toRingHom (ExtendedRobbaRing.frobeniusEquiv hpow hπ hc))}
  {i : M.carrier →ₗ[ExtendedRobbaRing hpow hπ hc] (κ → ExtendedRobbaRing hpow hπ hc)}
  {p : (κ → ExtendedRobbaRing hpow hπ hc) →ₗ[ExtendedRobbaRing hpow hπ hc] M.carrier}

private theorem nonempty_coordinates (hp : p ∘ₗ i = .id) : Nonempty (Coordinates e he M i) := by
  have hpi (m : M.carrier) : p (i m) = m := LinearMap.congr_fun hp m
  obtain ⟨U₀, V₀, hU₀, hV₀⟩ := M.exists_mulVec_of_comp_eq_id hp
  simp only [RingHom.coe_coe] at hU₀ hV₀
  obtain ⟨r, hr, w, hw⟩ := ExtendedRobbaRing.exists_lift
    (Sum.elim (fun a : κ × κ ↦ U₀ a.1 a.2) (fun a : κ × κ ↦ V₀ a.1 a.2))
  have hr' : r ≤ q * r := le_mul_of_one_le_left hr.le (Nat.one_le_cast.2 Nat.card_pos)
  let U : Matrix κ κ (D r) := .of fun j k ↦ w (.inl (j, k))
  let V : Matrix κ κ (D r) := .of fun j k ↦ w (.inr (j, k))
  have hU : U.map (of hpow hπ hc hr) = U₀ := Matrix.ext fun j k ↦ hw (.inl (j, k))
  have hV : V.map (of hpow hπ hc hr) = V₀ := Matrix.ext fun j k ↦ hw (.inr (j, k))
  have hF (x : (fixedVectors e he).obj M) := M.frobenius_fixedVectorsι e he x
  have hV' (x : (fixedVectors e he).obj M) :
      ExtendedRobbaRing.frobeniusEquiv hpow hπ hc ∘ i (M.fixedVectorsι e he x) =
        V₀ *ᵥ i (M.fixedVectorsι e he x) := by
    rw [hV₀, hF]
  choose y hy using fun x : (fixedVectors e he).obj M ↦
    ExtendedRobbaRing.exists_of_comp_eq_of_frobeniusEquiv_comp_eq_mulVec hr V
      (v := i (M.fixedVectorsι e he x)) (by rw [hV]; exact hV' x)
  have hy' (x) (z : κ → D (q * r)) (hz : of hpow hπ hc (hr.trans_le hr') ∘ z =
      i (M.fixedVectorsι e he x)) : y x = z := (of_injective _).comp_left ((hy x).trans hz.symm)
  have hyU (x) : puncturedDiscRestrict hpow hπ hc hr' ∘ y x =
      U *ᵥ (puncturedDiscFrobenius hpow hπ hc r ∘ y x) := by
    refine (of_injective hr).comp_left ?_
    simp only [← NonUnitalRingHomClass.map_mulVec_comp, of_comp_puncturedDiscRestrict_comp,
      ← frobeniusEquiv_comp_of_comp, hy, hU, ← hU₀, hpi, hF]
  refine ⟨⟨r, hr, hr', U, V, AddMonoidHom.mk' y fun a b ↦ hy' _ _ ?_, by simpa using hy,
    by simpa using hyU, fun x ↦ ?_, ?_⟩⟩
  · rw [map_add, map_add, ← hy, ← hy]
    exact funext fun k ↦ map_add _ _ _
  · refine (of_injective hr).comp_left ?_
    simp only [AddMonoidHom.mk'_apply, ← NonUnitalRingHomClass.map_mulVec_comp,
      of_comp_puncturedDiscRestrict_comp, ← frobeniusEquiv_comp_of_comp, hy, hV]
    exact hV' x
  · -- The coordinates are the solutions of the first equation: a solution `z` is the coordinate
    -- vector of the fixed vector `p z`.
    have : Set.range y = {z | puncturedDiscRestrict hpow hπ hc hr' ∘ z =
        U *ᵥ (puncturedDiscFrobenius hpow hπ hc r ∘ z)} := by
      refine Set.Subset.antisymm ?_ fun z hz ↦ ?_
      · rintro _ ⟨x, rfl⟩
        exact hyU x
      · have h := congrArg (of hpow hπ hc hr ∘ ·) (Set.mem_ofPred.1 hz)
        simp only [← NonUnitalRingHomClass.map_mulVec_comp, of_comp_puncturedDiscRestrict_comp,
          ← frobeniusEquiv_comp_of_comp, hU, ← hU₀] at h
        have hfix : M.frobenius (p (of hpow hπ hc (hr.trans_le hr') ∘ z)) =
            p (of hpow hπ hc (hr.trans_le hr') ∘ z) := by
          rw [← hpi (M.frobenius _), ← h]
        obtain ⟨x, hx⟩ := (M.mem_range_fixedVectorsι_iff e he).2 hfix
        exact ⟨x, hy' x z (by rw [hx, ← hfix]; exact h)⟩
    rw [AddMonoidHom.mk'_apply, this]
    exact isClosed_setOf_puncturedDiscRestrict_comp_eq_mulVec hr' U

variable {e he}

/-- The coordinates of the fixed vectors for any other linear map `j : M → ℛ^κ'` are given by a
matrix, over a small punctured disc. -/
private theorem Coordinates.exists_mulVec_eq (C : Coordinates e he M i) (hp : p ∘ₗ i = .id)
    [Finite κ'] (j : M.carrier →ₗ[ExtendedRobbaRing hpow hπ hc] (κ' → ExtendedRobbaRing hpow hπ hc))
    {R : ℝ} (hR : 0 < R) : ∃ (r : ℝ) (hr : 0 < r) (_ : r ≤ R) (h : r ≤ q * C.r)
      (T : Matrix κ' κ (D r)), ∀ x, of hpow hπ hc hr ∘
        (T *ᵥ (puncturedDiscRestrict hpow hπ hc h ∘ C.y x)) = j (M.fixedVectorsι e he x) := by
  classical
  obtain ⟨r, hr, w, hw⟩ := ExtendedRobbaRing.exists_lift
    fun a : κ' × κ ↦ LinearMap.toMatrix' (j ∘ₗ p) a.1 a.2
  have hr' : 0 < min r (min R (q * C.r)) := lt_min hr (lt_min hR (C.hr.trans_le C.hr'))
  refine ⟨_, hr', (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _), .of fun k l ↦
      puncturedDiscRestrict hpow hπ hc (min_le_left _ _) (w (k, l)), fun x ↦ ?_⟩
  have hT : (Matrix.of fun k l ↦ puncturedDiscRestrict hpow hπ hc
      (min_le_left r (min R (q * C.r))) (w (k, l))).map (of hpow hπ hc hr') =
        LinearMap.toMatrix' (j ∘ₗ p) :=
    Matrix.ext fun k l ↦ (ExtendedRobbaRing.of_puncturedDiscRestrict ..).trans (hw (k, l))
  simp only [← NonUnitalRingHomClass.map_mulVec_comp, of_comp_puncturedDiscRestrict_comp,
    C.of_y, hT]
  rw [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply]
  exact congrArg j (LinearMap.congr_fun hp _)

private theorem Coordinates.isClosedEmbedding [τ : TopologicalSpace ((fixedVectors e he).obj M)]
    (C : Coordinates e he M i) (hp : p ∘ₗ i = .id) (hτ : τ = .induced C.y inferInstance)
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (htr : t ≤ q * C.r) :
    IsClosedEmbedding fun x ↦ puncturedDiscToInterval hs hst htr ∘ C.y x := by
  have hi : Function.Injective i := Function.LeftInverse.injective (LinearMap.congr_fun hp)
  have hy : IsClosedEmbedding C.y := ⟨⟨⟨hτ⟩, fun x x' h ↦
    M.fixedVectorsι_injective e he (hi (by rw [← C.of_y, ← C.of_y, h]))⟩, C.isClosed_range⟩
  exact hy.puncturedDiscToInterval_comp C.hr' C.hU C.hV hs hst htr

variable {K' : Type*} [CommRing K'] {e' : K' →+* ExtendedRobbaRing hpow hπ hc}
  {he' : ∀ a, RingHomClass.toRingHom (ExtendedRobbaRing.frobeniusEquiv hpow hπ hc) (e' a) = e' a}
  {M' : FrobeniusModuleCat
    (RingHomClass.toRingHom (ExtendedRobbaRing.frobeniusEquiv hpow hπ hc))}
  [Fintype κ']
  {i' : M'.carrier →ₗ[ExtendedRobbaRing hpow hπ hc] (κ' → ExtendedRobbaRing hpow hπ hc)}
  {p' : (κ' → ExtendedRobbaRing hpow hπ hc) →ₗ[ExtendedRobbaRing hpow hπ hc] M'.carrier}

/-- A map of fixed vectors that is induced by an `ℛ`-linear map is continuous for the topologies
given by coordinates. -/
private theorem Coordinates.continuous [t : TopologicalSpace ((fixedVectors e he).obj M)]
    [t' : TopologicalSpace ((fixedVectors e' he').obj M')]
    (C : Coordinates e he M i) (hp : p ∘ₗ i = .id) (ht : t = .induced C.y inferInstance)
    (C' : Coordinates e' he' M' i') (hp' : p' ∘ₗ i' = .id) (ht' : t' = .induced C'.y inferInstance)
    (l : M.carrier →ₗ[ExtendedRobbaRing hpow hπ hc] M'.carrier)
    {g : (fixedVectors e he).obj M → (fixedVectors e' he').obj M'}
    (hg : ∀ x, M'.fixedVectorsι e' he' (g x) = l (M.fixedVectorsι e he x)) : Continuous g := by
  obtain ⟨r, hr, hr', h, T, hT⟩ := C.exists_mulVec_eq hp (i' ∘ₗ l)
    (R := q * C'.r) (C'.hr.trans_le C'.hr')
  have hy (x) : puncturedDiscRestrict hpow hπ hc hr' ∘ C'.y (g x) =
      T *ᵥ (puncturedDiscRestrict hpow hπ hc h ∘ C.y x) :=
    (of_injective hr).comp_left <| by
      simp only [hT, of_comp_puncturedDiscRestrict_comp, C'.of_y, hg, LinearMap.comp_apply]
  have hC : Continuous C.y := continuous_iff_le_induced.2 ht.le
  refine (C'.isClosedEmbedding hp' ht' hr le_rfl hr').isInducing.continuous_iff.2 ?_
  have : (fun x ↦ puncturedDiscToInterval hr le_rfl hr' ∘ C'.y x) ∘ g = fun x ↦
      puncturedDiscToInterval hr le_rfl le_rfl ∘
        (T *ᵥ (puncturedDiscRestrict hpow hπ hc h ∘ C.y x)) :=
    funext fun x ↦ by
      rw [← hy, puncturedDiscToInterval_comp_puncturedDiscRestrict_comp, Function.comp_apply]
  rw [this]
  have hT' : Continuous fun x ↦ T *ᵥ (puncturedDiscRestrict hpow hπ hc h ∘ C.y x) :=
    continuous_const.matrix_mulVec (continuous_pi fun k ↦
      (continuous_puncturedDiscRestrict _).comp ((continuous_apply k).comp hC))
  exact continuous_pi fun k ↦
    (continuous_puncturedDiscToInterval ..).comp ((continuous_apply k).comp hT')

end Coordinates

/-! ### The topology -/

section Topology

variable (M : FrobeniusModuleCat
    (RingHomClass.toRingHom (ExtendedRobbaRing.frobeniusEquiv hpow hπ hc)))
  [Module.Finite (ExtendedRobbaRing hpow hπ hc) M.carrier]
  [Module.Projective (ExtendedRobbaRing hpow hπ hc) M.carrier]

private theorem exists_presentation : ∃ (n : ℕ) (i : M.carrier →ₗ[ℛ] (Fin n → ℛ))
    (p : (Fin n → ℛ) →ₗ[ℛ] M.carrier), p ∘ₗ i = .id :=
  let ⟨n, p, i, _, _, h⟩ := Module.Finite.exists_comp_eq_id_of_projective ℛ M.carrier
  ⟨n, i, p, h⟩

private theorem chosen_comp_eq_id : (exists_presentation M).choose_spec.choose_spec.choose ∘ₗ
    (exists_presentation M).choose_spec.choose = .id :=
  (exists_presentation M).choose_spec.choose_spec.choose_spec

/-- Coordinates of the fixed vectors in a chosen presentation of `M`. -/
private def chosenCoordinates :
    Coordinates e he M (exists_presentation M).choose_spec.choose :=
  (nonempty_coordinates e he (chosen_comp_eq_id M)).some

/-- **The canonical topology of the Frobenius-fixed vectors** of a finite projective Frobenius
module over the relative Robba ring. -/
@[no_expose]
instance instTopologicalSpaceFixedVectors : TopologicalSpace ((fixedVectors e he).obj M) :=
  .induced (chosenCoordinates e he M).y inferInstance

variable {e he M}

/-- The canonical topology is given by the coordinates in every presentation. -/
private theorem Coordinates.topology_eq
    {i : M.carrier →ₗ[ExtendedRobbaRing hpow hπ hc] (κ → ExtendedRobbaRing hpow hπ hc)}
    {p : (κ → ExtendedRobbaRing hpow hπ hc) →ₗ[ExtendedRobbaRing hpow hπ hc] M.carrier}
    (C : Coordinates e he M i) (hp : p ∘ₗ i = .id) :
    instTopologicalSpaceFixedVectors e he M = .induced C.y inferInstance := by
  have h₀ := chosen_comp_eq_id M
  let C₀ := chosenCoordinates e he M
  exact le_antisymm
    (continuous_id_iff_le.1 <| C₀.continuous (t' := .induced C.y inferInstance) h₀ rfl C hp rfl
      .id fun _ ↦ rfl)
    (continuous_id_iff_le.1 <| C.continuous (t := .induced C.y inferInstance) hp rfl C₀ h₀ rfl
      .id fun _ ↦ rfl)

instance : IsTopologicalAddGroup ((fixedVectors e he).obj M) :=
  isTopologicalAddGroup_induced (chosenCoordinates e he M).y

instance : T2Space ((fixedVectors e he).obj M) :=
  let C := chosenCoordinates e he M
  (C.isClosedEmbedding (chosen_comp_eq_id M) rfl C.hr le_rfl
    C.hr').isEmbedding.t2Space

/-- **Linear maps act continuously on fixed vectors.** A map between the fixed vectors of two finite
projective Frobenius modules is continuous if it is induced by an `ℛ`-linear map `l`. The two
modules of fixed vectors can be over different coefficient rings, and `l` need not commute with the
Frobenius. -/
theorem _root_.LinearMap.continuous_of_fixedVectorsι_apply_eq {K' : Type*} [CommRing K']
    {e' : K' →+* ExtendedRobbaRing hpow hπ hc}
    {he' : ∀ a, RingHomClass.toRingHom (ExtendedRobbaRing.frobeniusEquiv hpow hπ hc) (e' a) = e' a}
    {M' : FrobeniusModuleCat φ} [Module.Finite ℛ M'.carrier] [Module.Projective ℛ M'.carrier]
    (l : M.carrier →ₗ[ℛ] M'.carrier) {g : (fixedVectors e he).obj M → (fixedVectors e' he').obj M'}
    (hg : ∀ x, M'.fixedVectorsι e' he' (g x) = l (M.fixedVectorsι e he x)) : Continuous g :=
  (chosenCoordinates e he M).continuous (chosen_comp_eq_id M) rfl (chosenCoordinates e' he' M')
    (chosen_comp_eq_id M') rfl l hg

/-- Morphisms of Frobenius modules act continuously on fixed vectors. -/
@[fun_prop]
theorem continuous_fixedVectors_map {M' : FrobeniusModuleCat φ} [Module.Finite ℛ M'.carrier]
    [Module.Projective ℛ M'.carrier] (g : M ⟶ M') : Continuous ((fixedVectors e he).map g) :=
  g.hom.f.hom.continuous_of_fixedVectorsι_apply_eq (fixedVectorsι_map e he g)

instance : ContinuousConstSMul K ((fixedVectors e he).obj M) :=
  ⟨fun a ↦ (LinearMap.lsmul ℛ M.carrier (e a)).continuous_of_fixedVectorsι_apply_eq fun x ↦
    (M.fixedVectorsι e he).map_smulₛₗ a x⟩

variable (e he) in
omit [Fintype κ] in
/-- **The topology of the fixed vectors is given by a single annulus.** Let `i : M → ℛ^κ` be the
inclusion of a direct summand. The coordinates of the fixed vectors of `M` are defined on a common
punctured disc with exponents in `(0, r]`, and for every annulus in this disc, restricting them to
the annulus is a closed embedding of the fixed vectors into a finite power of a Banach ring. -/
theorem exists_isClosedEmbedding_fixedVectors [Finite κ] {i : M.carrier →ₗ[ℛ] (κ → ℛ)}
    {p : (κ → ℛ) →ₗ[ℛ] M.carrier} (hp : p ∘ₗ i = .id) :
    ∃ (r : ℝ) (hr : 0 < r) (y : (fixedVectors e he).obj M →+ (κ → D r)),
      (∀ x, of hpow hπ hc hr ∘ y x = i (M.fixedVectorsι e he x)) ∧
        ∀ {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (htr : t ≤ r),
          IsClosedEmbedding fun x ↦ puncturedDiscToInterval hs hst htr ∘ y x :=
  let _ := Fintype.ofFinite κ
  let ⟨C⟩ := nonempty_coordinates e he hp
  ⟨_, C.hr.trans_le C.hr', C.y, C.of_y, C.isClosedEmbedding hp (C.topology_eq hp)⟩

variable (e he) in
omit [Module.Finite ℛ M.carrier] [Module.Projective ℛ M.carrier] in
/-- **Comparison of the norms on fixed vectors.** Let `i : M → ℛ^κ` be the inclusion of a direct
summand and `j : M → ℛ^κ'` any `ℛ`-linear map. The coordinates `y x` of `i x` and `y' x` of `j x`,
for all fixed vectors `x` of `M`, are defined on a common punctured disc with exponents in `(0, r]`.
For any two annuli in this disc, the norm of `y' x` on the second annulus is at most a constant
multiple of the norm of `y x` on the first one, for all `x`. For `j = i` this shows that the norms
for any two annuli are equivalent. If `j` is also the inclusion of a direct summand, the bound in
the other direction is this theorem with `i` and `j` exchanged. -/
theorem exists_forall_norm_fixedVectors_le [Fintype κ'] {i : M.carrier →ₗ[ℛ] (κ → ℛ)}
    {p : (κ → ℛ) →ₗ[ℛ] M.carrier} (hp : p ∘ₗ i = .id) (j : M.carrier →ₗ[ℛ] (κ' → ℛ)) :
    ∃ (r : ℝ) (hr : 0 < r) (y : (fixedVectors e he).obj M →+ (κ → D r))
      (y' : (fixedVectors e he).obj M →+ (κ' → D r)),
      (∀ x, of hpow hπ hc hr ∘ y x = i (M.fixedVectorsι e he x)) ∧
      (∀ x, of hpow hπ hc hr ∘ y' x = j (M.fixedVectorsι e he x)) ∧
        ∀ {s t s' t' : ℝ} (hs : 0 < s) (hst : s ≤ t) (htr : t ≤ r)
          (hs' : 0 < s') (hst' : s' ≤ t') (htr' : t' ≤ r), ∃ B : ℝ, ∀ x,
            ‖puncturedDiscToInterval hs' hst' htr' ∘ y' x‖ ≤
              B * ‖puncturedDiscToInterval hs hst htr ∘ y x‖ := by
  obtain ⟨C⟩ := nonempty_coordinates e he hp
  obtain ⟨r, hr, -, h, T, hT⟩ := C.exists_mulVec_eq hp j one_pos
  let y : (fixedVectors e he).obj M →+ (κ → D r) :=
    ((puncturedDiscRestrict hpow hπ hc h).toLinearMap.toAddMonoidHom.compLeft κ).comp C.y
  let y' : (fixedVectors e he).obj M →+ (κ' → D r) := T.mulVecLin.toAddMonoidHom.comp y
  have hy (x) : y x = puncturedDiscRestrict hpow hπ hc h ∘ C.y x := by
    ext
    simp [y]
  have hy' (x) : y' x = T *ᵥ y x := by simp [y']
  refine ⟨r, hr, y, y', fun x ↦ by rw [hy, of_comp_puncturedDiscRestrict_comp, C.of_y],
    fun x ↦ by rw [hy', hy, hT], fun hs hst htr hs' hst' htr' ↦ ?_⟩
  obtain ⟨B, hB⟩ := exists_forall_norm_puncturedDiscToInterval_le C.hr' C.U C.V hs hst
    (htr.trans h) hs' hst' (htr'.trans h)
  refine ⟨‖T.map (puncturedDiscToInterval hs' hst' htr')‖ * B, fun x ↦ ?_⟩
  have hres {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (htr : t ≤ r) :
      puncturedDiscToInterval hs hst htr ∘ y x =
        puncturedDiscToInterval hs hst (htr.trans h) ∘ C.y x := by
    rw [hy, puncturedDiscToInterval_comp_puncturedDiscRestrict_comp]
  rw [hy', hres, mul_assoc]
  refine (norm_puncturedDiscToInterval_comp_mulVec_le ..).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [hres]
  exact hB _ (C.hU x) (C.hV x)

end Topology

/-! ### The Banach space of fixed vectors -/

variable {e he} in
omit [Fintype κ] in
/-- Coordinates of fixed vectors on a punctured disc are `O`-linear, if `e` extends the structure
map `O → ℛ`. -/
theorem coordinates_algebraMap_smul [Algebra O K]
    (heO : ∀ a, e (algebraMap O K a) = algebraMap O (ExtendedRobbaRing hpow hπ hc) a)
    {M : FrobeniusModuleCat φ} {i : M.carrier →ₗ[ℛ] (κ → ℛ)} {r : ℝ} (hr : 0 < r)
    {y : (fixedVectors e he).obj M → κ → D r}
    (hy : ∀ x, of hpow hπ hc hr ∘ y x = i (M.fixedVectorsι e he x)) (a : O)
    (x : (fixedVectors e he).obj M) : y (algebraMap O K a • x) = a • y x := by
  refine (of_injective hr).comp_left ?_
  simp only [hy, map_smulₛₗ, heO, RingHom.id_apply]
  rw [← hy]
  ext k
  simp [Algebra.smul_def]

section Banach

variable {E : Type v} [NormedField E] [Algebra O E] [IsLocalization.Away π E]

variable {e : E →+* ExtendedRobbaRing hpow hπ hc}
  {he : ∀ a, RingHomClass.toRingHom (ExtendedRobbaRing.frobeniusEquiv hpow hπ hc) (e a) = e a}
  (M : FrobeniusModuleCat
    (RingHomClass.toRingHom (ExtendedRobbaRing.frobeniusEquiv hpow hπ hc)))
  [Module.Finite (ExtendedRobbaRing hpow hπ hc) M.carrier]
  [Module.Projective (ExtendedRobbaRing hpow hπ hc) M.carrier]

variable (e he)

variable {M} in
/-- **The norm of an annulus defines a Banach norm on the fixed vectors.** Let `E = O[1/π]` be a
normed field with `‖a‖ ≤ 1` for `a` in `O` and `‖π‖ < 1`, and let `y` be coordinates of the fixed
vectors on a punctured disc. If restricting `y` to an annulus is a closed embedding, as it is for
the coordinates in `TauCeti.RamifiedWittVector.exists_isClosedEmbedding_fixedVectors`, then the
power with exponent `log_c ‖π‖` of the norm on this annulus is a complete ultrametric norm that
defines the canonical topology and is homogeneous for the norm of `E`. -/
theorem exists_nonarchAddGroupNorm_fixedVectors_eq_norm_rpow
    (heO : ∀ a, e (algebraMap O E a) = algebraMap O (ExtendedRobbaRing hpow hπ hc) a)
    (hE : ∀ a : O, ‖algebraMap O E a‖ ≤ 1) (hE' : ‖algebraMap O E π‖ < 1)
    {i : M.carrier →ₗ[ℛ] (κ → ℛ)} {r : ℝ} (hr : 0 < r) {y : (fixedVectors e he).obj M →+ (κ → D r)}
    (hy : ∀ x, of hpow hπ hc hr ∘ y x = i (M.fixedVectorsι e he x))
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (htr : t ≤ r)
    (hemb : IsClosedEmbedding fun x ↦ puncturedDiscToInterval hs hst htr ∘ y x) :
    ∃ N : NonarchAddGroupNorm ((fixedVectors e he).obj M),
      (∀ x, N x = ‖puncturedDiscToInterval hs hst htr ∘ y x‖ ^ Real.logb c ‖algebraMap O E π‖) ∧
        (∀ (a : E) x, N (a • x) = ‖a‖ * N x) ∧
          (AddGroupNorm.ofClass N).toNormedAddCommGroup.toUniformSpace.toTopologicalSpace =
              instTopologicalSpaceFixedVectors e he M ∧
            @CompleteSpace _ (AddGroupNorm.ofClass N).toNormedAddCommGroup.toUniformSpace := by
  let ρ : (fixedVectors e he).obj M →+ (κ → IntervalRing hpow hπ hc hs (hs.trans_le hst)) :=
    ((puncturedDiscToInterval hs hst htr).toLinearMap.toAddMonoidHom.compLeft κ).comp y
  have hρ (x) : ρ x = puncturedDiscToInterval hs hst htr ∘ y x := by
    ext
    simp [ρ]
  have hsmul (a : O) (x) : ρ (algebraMap O E a • x) = a • ρ x := by
    ext k
    simp [hρ, coordinates_algebraMap_smul heO hr hy, Algebra.smul_def, AlgHom.map_algebraMap]
  -- The norm of an annulus scales by `c` under `π`, so a power of it scales by `‖π‖`.
  have hπE : 0 < ‖algebraMap O E π‖ :=
    norm_pos_iff.2 (IsLocalization.Away.algebraMap_isUnit π).ne_zero
  have hα := Real.logb_pos_of_base_lt_one hc.1 hc.2 hπE hE'
  obtain ⟨N, hN, htop, hcomplete⟩ :=
    (show IsClosedEmbedding ρ from funext hρ ▸ hemb).exists_nonarchAddGroupNorm_eq_norm_rpow hα
  have hNO (a : O) (x) : N (algebraMap O E a • x) ≤ N x := by
    rw [hN, hN, hsmul]
    exact Real.rpow_le_rpow (norm_nonneg _) (norm_smul_pi_intervalRing_le a _) hα.le
  have hNπ (x) : N (algebraMap O E π • x) = ‖algebraMap O E π‖ * N x := by
    rw [hN, hN, hsmul, norm_self_smul_pi_intervalRing,
      Real.mul_rpow hc.1.le (norm_nonneg _), Real.rpow_logb hc.1 hc.2.ne hπE]
  have hreg : π ∈ nonZeroDivisors O := Fact.out
  have hprime : Prime π := (Ideal.span_singleton_prime (nonZeroDivisors.ne_zero hreg)).1
    ((Fact.out : maximalIdeal O = Ideal.span {π}) ▸ inferInstance)
  exact ⟨N, fun x ↦ by rw [hN, hρ], IsLocalization.Away.map_smul_eq_norm_mul_of_prime π hprime
    (isRegular_iff_mem_nonZeroDivisors.2 hreg).left (fun u ↦ norm_map_eq_one_of_isUnit hE u.isUnit)
    (map_zero N) (fun u ↦ hNO u) hNπ, htop, hcomplete⟩

/-- **The Frobenius-fixed vectors form a Banach space over `E = O[1/π]`.** For every norm on the
field `E` with `‖a‖ ≤ 1` for `a` in `O` and `‖π‖ < 1`, the canonical topology on the fixed vectors
is defined by a complete ultrametric norm that is homogeneous for the norm of `E`. The hypothesis on
`e` says that it is the canonical map `IsLocalization.Away.lift`, whose image is fixed by the
Frobenius (`TauCeti.RamifiedWittVector.ExtendedRobbaRing.frobeniusEquiv_awayLift`). -/
theorem exists_nonarchAddGroupNorm_fixedVectors
    (heO : ∀ a, e (algebraMap O E a) = algebraMap O (ExtendedRobbaRing hpow hπ hc) a)
    (hE : ∀ a : O, ‖algebraMap O E a‖ ≤ 1) (hE' : ‖algebraMap O E π‖ < 1) :
    ∃ N : NonarchAddGroupNorm ((fixedVectors e he).obj M),
      (∀ (a : E) x, N (a • x) = ‖a‖ * N x) ∧
        (AddGroupNorm.ofClass N).toNormedAddCommGroup.toUniformSpace.toTopologicalSpace =
            instTopologicalSpaceFixedVectors e he M ∧
          @CompleteSpace _ (AddGroupNorm.ofClass N).toNormedAddCommGroup.toUniformSpace := by
  obtain ⟨n, i, p, hp⟩ := exists_presentation M
  obtain ⟨r, hr, y, hy, hemb⟩ := exists_isClosedEmbedding_fixedVectors e he hp
  obtain ⟨N, -, hN⟩ := exists_nonarchAddGroupNorm_fixedVectors_eq_norm_rpow e he heO hE hE' hr hy hr
    le_rfl le_rfl (hemb hr le_rfl le_rfl)
  exact ⟨N, hN⟩

/-- The fixed vectors form a topological vector space over the normed field `E = O[1/π]` if
`‖a‖ ≤ 1` for `a` in `O` and `e` is the canonical map. The case `‖π‖ = 1` is included. -/
theorem continuousSMul_fixedVectors
    (heO : ∀ a, e (algebraMap O E a) = algebraMap O (ExtendedRobbaRing hpow hπ hc) a)
    (hE : ∀ a : O, ‖algebraMap O E a‖ ≤ 1) : ContinuousSMul E ((fixedVectors e he).obj M) := by
  rcases (hE π).lt_or_eq with hE' | hE'
  · obtain ⟨N, hN, htop, -⟩ := exists_nonarchAddGroupNorm_fixedVectors e he M heO hE hE'
    rw [← htop]
    let _ := (AddGroupNorm.ofClass N).toNormedAddCommGroup
    let _ : NormedSpace E ((fixedVectors e he).obj M) := { norm_smul_le a x := (hN a x).le }
    infer_instance
  · -- If `‖π‖ = 1`, the norm of `E` is trivial.
    have h (a : E) : ‖a‖ ≤ 1 := by
      obtain ⟨m, b, hb⟩ := IsLocalization.Away.surj π a
      simpa [← hb, hE'] using hE b
    have : DiscreteTopology E :=
      NormedField.discreteTopology_of_bddAbove_range_norm ⟨1, Set.forall_mem_range.2 h⟩
    exact ⟨continuous_prod_of_discrete_left.2 continuous_const_smul⟩

end Banach

/-! ### Twisted invariants -/

section Twisted

variable (M : FrobeniusModuleCat
    (RingHomClass.toRingHom (ExtendedRobbaRing.frobeniusEquiv hpow hπ hc))) (n : ℤ)

/-- **The twisted invariants** `Γ_n(M) = ker (F - πⁿ)` of a Frobenius module over the relative Robba
ring: the vectors fixed by the Frobenius of the twist of `M` by `π⁻ⁿ`. For finite projective `M` it
has the canonical topology of the fixed vectors. -/
abbrev twistedInvariants : ModuleCat K :=
  (fixedVectors e he).obj (M.twist (ExtendedRobbaRing.isUnit_algebraMap_self.unit ^ n)⁻¹)

/-- The inclusion `Γ_n(M) → M`. -/
abbrev twistedInvariantsι : twistedInvariants e he M n →ₛₗ[e] M.carrier :=
  (M.twist (ExtendedRobbaRing.isUnit_algebraMap_self.unit ^ n)⁻¹).fixedVectorsι e he

/-- The image of `Γ_n(M) → M` is the eigenspace of the Frobenius for `πⁿ`. -/
theorem mem_range_twistedInvariantsι_iff {m : M.carrier} :
    m ∈ Set.range (twistedInvariantsι e he M n) ↔
      M.frobenius m = ((ExtendedRobbaRing.isUnit_algebraMap_self.unit ^ n : ℛˣ) : ℛ) • m :=
  (mem_range_fixedVectorsι_iff e he _).trans (M.twist_inv_frobenius_apply_eq_self_iff _ m)

/-- The vectors in `Γ_n(M)` are eigenvectors of the Frobenius of `M` for `πⁿ`. -/
@[simp]
theorem frobenius_twistedInvariantsι (x : twistedInvariants e he M n) :
    M.frobenius (twistedInvariantsι e he M n x) =
      ((ExtendedRobbaRing.isUnit_algebraMap_self.unit ^ n : ℛˣ) : ℛ) •
        twistedInvariantsι e he M n x :=
  (mem_range_twistedInvariantsι_iff e he M n).1 ⟨x, rfl⟩

variable {M} in
/-- **Universal property of `Γ_n(M)`.** A map `h : P → M` from a `K`-module, semilinear along `e`
and with values in the eigenspace of the Frobenius for `πⁿ`, factors through a `K`-linear map
`P → Γ_n(M)`. -/
def twistedInvariantsLift {P : Type*} [AddCommGroup P] [Module K P] (h : P →ₛₗ[e] M.carrier)
    (hF : ∀ x, M.frobenius (h x) =
      ((ExtendedRobbaRing.isUnit_algebraMap_self.unit ^ n : ℛˣ) : ℛ) • h x) :
    P →ₗ[K] twistedInvariants e he M n :=
  fixedVectorsLift (M := M.twist (ExtendedRobbaRing.isUnit_algebraMap_self.unit ^ n)⁻¹) he h
    fun x ↦ (M.twist_inv_frobenius_apply_eq_self_iff _ _).2 (hF x)

variable {M} in
@[simp]
theorem twistedInvariantsι_twistedInvariantsLift {P : Type*} [AddCommGroup P] [Module K P]
    (h : P →ₛₗ[e] M.carrier)
    (hF : ∀ x, M.frobenius (h x) =
      ((ExtendedRobbaRing.isUnit_algebraMap_self.unit ^ n : ℛˣ) : ℛ) • h x) (x : P) :
    twistedInvariantsι e he M n (twistedInvariantsLift e he n h hF x) = h x :=
  fixedVectorsι_fixedVectorsLift he _ _ x

/-- The invariants `Γ_0(M)` are the Frobenius-fixed vectors of `M`. -/
@[simp]
theorem twistedInvariants_zero : twistedInvariants e he M 0 = (fixedVectors e he).obj M := by
  rw [twistedInvariants, zpow_zero, inv_one, twist_one]

variable {M} {M' : FrobeniusModuleCat
  (RingHomClass.toRingHom (ExtendedRobbaRing.frobeniusEquiv hpow hπ hc))} (g : M ⟶ M')

/-- **The functor `Γ_n`** from Frobenius modules over the relative Robba ring to `K`-modules, with
values `TauCeti.RamifiedWittVector.twistedInvariants`. -/
@[expose]
def twistedInvariantsFunctor : FrobeniusModuleCat φ ⥤ ModuleCat K :=
  twistFunctor (ExtendedRobbaRing.isUnit_algebraMap_self.unit ^ n)⁻¹ ⋙ fixedVectors e he

/-- The functor `Γ_n` takes `M` to `Γ_n(M)`. -/
@[simp]
theorem twistedInvariantsFunctor_obj (M : FrobeniusModuleCat φ) :
    (twistedInvariantsFunctor e he n).obj M = twistedInvariants e he M n := (rfl)

/-- On twisted invariants, the map induced by a morphism `g` is `g`. -/
@[simp]
theorem twistedInvariantsι_map (x : twistedInvariants e he M n) :
    twistedInvariantsι e he M' n ((twistedInvariantsFunctor e he n).map g x) =
      g.hom.f (twistedInvariantsι e he M n x) := by
  refine (fixedVectorsι_map e he _ x).trans ?_
  rw [twistFunctor_map_hom_f]

/-- **Morphisms of Frobenius modules act continuously on `Γ_n`.** -/
@[fun_prop]
theorem continuous_twistedInvariantsFunctor_map [Module.Finite ℛ M.carrier]
    [Module.Projective ℛ M.carrier] [Module.Finite ℛ M'.carrier] [Module.Projective ℛ M'.carrier] :
    Continuous (X := twistedInvariants e he M n) (Y := twistedInvariants e he M' n)
      ((twistedInvariantsFunctor e he n).map g) :=
  LinearMap.continuous_of_fixedVectorsι_apply_eq (M := M.twist _) (M' := M'.twist _) g.hom.f.hom
    (twistedInvariantsι_map e he n g)

end Twisted

end TauCeti.RamifiedWittVector
