/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.FixedVectors.Basic
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Twist
public import TauCeti.RingTheory.WittVector.Ramified.RobbaRing.Basic

import TauCeti.Algebra.Category.FrobeniusModuleCat.SemilinearEquiv
import TauCeti.LinearAlgebra.Matrix.SemilinearMap
import TauCeti.RingTheory.WittVector.Ramified.RobbaRing.PuncturedDisc.NormEquivalence
import TauCeti.Topology.MetricSpace.Ultra.Completion
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Topology.MetricSpace.Ultra.Pi

/-!
# The topology of twisted Frobenius invariants over the relative Robba ring

Let `ℛ` be the relative Robba ring of an `O`-algebra `A` in which `π = 0`, with its Frobenius `φ`,
and let `M` be a finite projective Frobenius module over `ℛ`. For an integer `n`, the *twisted
invariants* of `M` are the vectors `Γ_n(M) = ker (F - πⁿ)`. They are a module over every ring `K`
with a map to `ℛ` whose image is fixed by `φ`, for instance over `O` and over `E = O[1/π]`
(`TauCeti.RamifiedWittVector.ExtendedRobbaRing.frobeniusEquiv_awayLift`). This file gives `Γ_n(M)`
its canonical topology and shows that it is a Banach space over `E`.

The vectors in `Γ_n(M)` are the vectors fixed by the Frobenius of the twist of `M` by `π⁻ⁿ`, so it
suffices to treat the fixed vectors `M^{F = 1}`. Write `M` as a direct summand of `ℛ^κ`. The
coordinate vector `y` of a fixed vector of `M` satisfies `y = U φ(y)` and `φ(y) = V y`, where `U`
and `V` are the matrices of the Frobenius and, up to a twist, of its inverse. They are defined on a
punctured disc with exponents in `(0, r]`. By the second equation the coordinates of all fixed
vectors extend to the disc with exponents in `(0, q r]`, and the first equation describes a closed
subgroup of the vectors of functions on this disc. On this subgroup the norms for all annuli are
equivalent, by `TauCeti.RamifiedWittVector.isClosedEmbedding_puncturedDiscToInterval_comp`.

The constants in the equivalences of norms depend on `n`.

## Main definitions

* `TauCeti.RamifiedWittVector.instTopologicalSpaceFixedVectors`: the canonical topology on the fixed
  vectors of a finite projective Frobenius module over `ℛ`.
* `TauCeti.RamifiedWittVector.twistedInvariants`: the module `Γ_n(M)`, with its inclusion
  `TauCeti.RamifiedWittVector.twistedInvariantsι` in `M`.

## Main results

* `TauCeti.RamifiedWittVector.exists_isClosedEmbedding_fixedVectors`: in every presentation of `M`
  and for every sufficiently small annulus, restriction to the annulus is a closed embedding of the
  fixed vectors into a finite power of a Banach ring. So the topology does not depend on the
  presentation and on the annulus.
* `TauCeti.RamifiedWittVector.exists_forall_norm_fixedVectors_le`: the coordinates of all fixed
  vectors in two presentations are defined on a common punctured disc, and the norms for all annuli
  in this disc and both presentations are equivalent.
* `TauCeti.RamifiedWittVector.continuous_of_fixedVectorsι_apply_eq`: maps of fixed vectors induced
  by `ℛ`-linear maps are continuous.
* `TauCeti.RamifiedWittVector.exists_addGroupNorm_fixedVectors`: the topology is defined by a
  complete ultrametric norm that is homogeneous over `E`.
* `TauCeti.RamifiedWittVector.mem_range_twistedInvariantsι_iff`: the image of `Γ_n(M)` in `M` is the
  eigenspace of the Frobenius for `πⁿ`.
* `TauCeti.RamifiedWittVector.continuous_twistedInvariantsMap`: morphisms of Frobenius modules act
  continuously on `Γ_n`.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Lemma 6.3.17.
-/

public section

noncomputable section

namespace TauCeti.RamifiedWittVector

open CategoryTheory IsLocalRing Set Filter Topology Matrix FrobeniusModuleCat Module
open scoped Matrix.Norms.Elementwise
open ExtendedRobbaRing (of of_injective)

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

variable {κ κ' : Type*}

private theorem q_mul_pos {r : ℝ} (hr : 0 < r) : 0 < q * r :=
  mul_pos (Nat.cast_pos.2 Nat.card_pos) hr

private theorem le_q_mul {r : ℝ} (hr : 0 < r) : r ≤ q * r :=
  le_mul_of_one_le_left hr.le (Nat.one_le_cast.2 Nat.card_pos)

private theorem of_comp_injective {r : ℝ} (hr : 0 < r) :
    Function.Injective fun y : κ → D r ↦ of hpow hπ hc hr ∘ y :=
  (of_injective hr).comp_left

private theorem of_comp_restrict {r r' : ℝ} (hr : 0 < r) (h : r ≤ r') (y : κ → D r') :
    of hpow hπ hc hr ∘ puncturedDiscRestrict hpow hπ hc h ∘ y =
      of hpow hπ hc (hr.trans_le h) ∘ y :=
  funext fun k ↦ by simp

private theorem of_comp_frobenius {r : ℝ} (hr : 0 < r) (y : κ → D (q * r)) :
    of hpow hπ hc hr ∘ puncturedDiscFrobenius hpow hπ hc r ∘ y =
      φ ∘ of hpow hπ hc (q_mul_pos hr) ∘ y :=
  funext fun k ↦ (ExtendedRobbaRing.frobeniusEquiv_of hr (y k)).symm

variable [Fintype κ]

private theorem of_comp_mulVec {r : ℝ} (hr : 0 < r) (U : Matrix κ' κ (D r)) (y : κ → D r) :
    of hpow hπ hc hr ∘ (U *ᵥ y) = U.map (of hpow hπ hc hr) *ᵥ (of hpow hπ hc hr ∘ y) :=
  funext fun k ↦ RingHom.map_mulVec (of hpow hπ hc hr).toRingHom U y k

/-- The solutions over `B_(0,q r]` of the equation `z = U φ(z)` over `B_(0,r]` form a closed set. -/
private theorem isClosed_setOf_restrict_eq {r : ℝ} (hr : 0 < r) (U : Matrix κ κ (D r)) :
    IsClosed {z : κ → D (q * r) | puncturedDiscRestrict hpow hπ hc (le_q_mul hr) ∘ z =
      U *ᵥ (puncturedDiscFrobenius hpow hπ hc r ∘ z)} :=
  isClosed_eq
    (continuous_pi fun k ↦ (continuous_puncturedDiscRestrict _).comp (continuous_apply k))
    (continuous_const.matrix_mulVec
      (continuous_pi fun k ↦ continuous_puncturedDiscFrobenius.comp (continuous_apply k)))

section Matrix

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {R : Type u} [CommRing R]

private theorem exists_eq_mulVec_comp {σ : R →+* R} (T : (κ → R) →ₛₗ[σ] (κ → R)) :
    ∃ U : Matrix κ κ R, ∀ v, T v = U *ᵥ (σ ∘ v) := by
  classical
  refine ⟨(Pi.basisFun R κ).toMatrix (T ∘ Pi.basisFun R κ), fun v ↦ funext fun j ↦ ?_⟩
  simpa [mulVec, dotProduct] using
    LinearMap.repr_apply_eq_sum_toMatrix (Φ := T) (e := Pi.basisFun R κ) v j

/-- The matrices of the Frobenius of `M` and of its inverse, for `M` a direct summand of a finite
free module. The second one is only needed on the fixed vectors. -/
private theorem exists_matrix {σ : R ≃+* R} (M : FrobeniusModuleCat (σ : R →+* R))
    {i : M.carrier →ₗ[R] (κ → R)} {p : (κ → R) →ₗ[R] M.carrier} (hp : p ∘ₗ i = .id) :
    ∃ U V : Matrix κ κ R, (∀ v, i (M.frobenius (p v)) = U *ᵥ (σ ∘ v)) ∧
      ∀ m, M.frobenius m = m → σ ∘ i m = V *ᵥ i m := by
  obtain ⟨U, hU⟩ := exists_eq_mulVec_comp (i ∘ₛₗ M.frobenius ∘ₛₗ p)
  -- The Frobenius of `R` cancels the inverse Frobenius of `M`, so this map is linear.
  let T : (κ → R) →ₗ[R] (κ → R) :=
    { toFun v := σ ∘ i (M.frobeniusEquiv.symm (p v))
      map_add' v w := funext fun k ↦ by simp
      map_smul' a v := funext fun k ↦ by simp [map_smulₛₗ] }
  obtain ⟨V, hV⟩ := exists_eq_mulVec_comp T
  refine ⟨U, V, hU, fun m hm ↦ ?_⟩
  have h : σ ∘ i (M.frobeniusEquiv.symm (p (i m))) = V *ᵥ i m := hV (i m)
  rwa [show p (i m) = m from LinearMap.congr_fun hp m,
    (M.frobeniusEquiv.symm_apply_eq).2 (hm.symm.trans (M.frobeniusEquiv_apply m).symm)] at h

end Matrix

/-! ### Coordinates of fixed vectors -/

/-- The coordinates of the Frobenius-fixed vectors of `M` for a linear map `i : M → ℛ^κ`, as
functions on a common punctured disc, with the matrices of the Frobenius and its inverse. -/
private structure Coordinates (M : FrobeniusModuleCat φ) (i : M.carrier →ₗ[ℛ] (κ → ℛ)) where
  /-- The matrices are defined on the punctured disc with exponents in `(0, r]`. -/
  r : ℝ
  hr : 0 < r
  /-- The matrix of the Frobenius. -/
  U : Matrix κ κ (D r)
  /-- The Frobenius twist of the matrix of the inverse of the Frobenius. -/
  V : Matrix κ κ (D r)
  /-- The coordinates are defined on the larger disc with exponents in `(0, q r]`. -/
  y : (fixedVectors e he).obj M →+ (κ → D (q * r))
  of_y : ∀ x, of hpow hπ hc (q_mul_pos hr) ∘ y x = i (M.fixedVectorsι e he x)
  hU : ∀ x, puncturedDiscRestrict hpow hπ hc (le_q_mul hr) ∘ y x =
    U *ᵥ (puncturedDiscFrobenius hpow hπ hc r ∘ y x)
  hV : ∀ x, puncturedDiscFrobenius hpow hπ hc r ∘ y x =
    V *ᵥ (puncturedDiscRestrict hpow hπ hc (le_q_mul hr) ∘ y x)
  isClosed_range : IsClosed (Set.range y)

section Coordinates

variable {M : FrobeniusModuleCat
    (RingHomClass.toRingHom (ExtendedRobbaRing.frobeniusEquiv hpow hπ hc))}
  {i : M.carrier →ₗ[ExtendedRobbaRing hpow hπ hc] (κ → ExtendedRobbaRing hpow hπ hc)}
  {p : (κ → ExtendedRobbaRing hpow hπ hc) →ₗ[ExtendedRobbaRing hpow hπ hc] M.carrier}

private theorem nonempty_coordinates (hp : p ∘ₗ i = .id) : Nonempty (Coordinates e he M i) := by
  have hpi (m : M.carrier) : p (i m) = m := LinearMap.congr_fun hp m
  -- The coercions of the Frobenius to a ring homomorphism and to a ring isomorphism are the same
  -- map.
  obtain ⟨U₀, V₀, hU₀, hV₀⟩ : ∃ U V : Matrix κ κ ℛ,
      (∀ v, i (M.frobenius (p v)) = U *ᵥ (φ ∘ v)) ∧
        ∀ m, M.frobenius m = m → φ ∘ i m = V *ᵥ i m := exists_matrix
    (σ := (ExtendedRobbaRing.frobeniusEquiv hpow hπ hc).toRingEquiv) M hp
  obtain ⟨r, hr, w, hw⟩ := ExtendedRobbaRing.exists_lift
    (Sum.elim (fun a : κ × κ ↦ U₀ a.1 a.2) (fun a : κ × κ ↦ V₀ a.1 a.2))
  let U : Matrix κ κ (D r) := .of fun j k ↦ w (.inl (j, k))
  let V : Matrix κ κ (D r) := .of fun j k ↦ w (.inr (j, k))
  have hU : U.map (of hpow hπ hc hr) = U₀ := Matrix.ext fun j k ↦ hw (.inl (j, k))
  have hV : V.map (of hpow hπ hc hr) = V₀ := Matrix.ext fun j k ↦ hw (.inr (j, k))
  have hF (x : (fixedVectors e he).obj M) := M.frobenius_fixedVectorsι e he x
  choose y hy using fun x : (fixedVectors e he).obj M ↦
    ExtendedRobbaRing.exists_of_comp_eq_of_frobeniusEquiv_comp_eq_mulVec hr V
      (v := i (M.fixedVectorsι e he x)) (by rw [hV]; exact hV₀ _ (hF x))
  have hy' (x) (z : κ → D (q * r)) (hz : of hpow hπ hc (q_mul_pos hr) ∘ z =
      i (M.fixedVectorsι e he x)) : y x = z := of_comp_injective _ ((hy x).trans hz.symm)
  have hyU (x) : puncturedDiscRestrict hpow hπ hc (le_q_mul hr) ∘ y x =
      U *ᵥ (puncturedDiscFrobenius hpow hπ hc r ∘ y x) := by
    refine of_comp_injective hr ?_
    simp only [of_comp_mulVec, of_comp_restrict, of_comp_frobenius, hy, hU, ← hU₀, hpi, hF]
  refine ⟨⟨r, hr, U, V, AddMonoidHom.mk' y fun a b ↦ hy' _ _ ?_, hy, hyU, fun x ↦ ?_, ?_⟩⟩
  · rw [map_add, map_add, ← hy, ← hy]
    exact funext fun k ↦ map_add _ _ _
  · refine of_comp_injective hr ?_
    simp only [AddMonoidHom.mk'_apply, of_comp_mulVec, of_comp_restrict, of_comp_frobenius, hy, hV]
    exact hV₀ _ (hF x)
  · -- The coordinates are the solutions of the first equation: a solution `z` is the coordinate
    -- vector of the fixed vector `p z`.
    have : Set.range y = {z | puncturedDiscRestrict hpow hπ hc (le_q_mul hr) ∘ z =
        U *ᵥ (puncturedDiscFrobenius hpow hπ hc r ∘ z)} := by
      refine Set.Subset.antisymm ?_ fun z hz ↦ ?_
      · rintro _ ⟨x, rfl⟩
        exact hyU x
      · have h := congrArg (of hpow hπ hc hr ∘ ·) (Set.mem_ofPred.1 hz)
        simp only [of_comp_mulVec, of_comp_restrict, of_comp_frobenius, hU, ← hU₀] at h
        have hfix : M.frobenius (p (of hpow hπ hc (q_mul_pos hr) ∘ z)) =
            p (of hpow hπ hc (q_mul_pos hr) ∘ z) := by
          rw [← hpi (M.frobenius _), ← h]
        obtain ⟨x, hx⟩ := (M.mem_range_fixedVectorsι_iff e he).2 hfix
        exact ⟨x, hy' x z (by rw [hx, ← hfix]; exact h)⟩
    exact (congrArg IsClosed this).mpr (isClosed_setOf_restrict_eq hr U)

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
  have hr' : 0 < min r (min R (q * C.r)) := lt_min hr (lt_min hR (q_mul_pos C.hr))
  refine ⟨_, hr', (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _), .of fun k l ↦
      puncturedDiscRestrict hpow hπ hc (min_le_left _ _) (w (k, l)), fun x ↦ ?_⟩
  have hT : (Matrix.of fun k l ↦ puncturedDiscRestrict hpow hπ hc
      (min_le_left r (min R (q * C.r))) (w (k, l))).map (of hpow hπ hc hr') =
        LinearMap.toMatrix' (j ∘ₗ p) :=
    Matrix.ext fun k l ↦ (ExtendedRobbaRing.of_puncturedDiscRestrict ..).trans (hw (k, l))
  simp only [of_comp_mulVec, of_comp_restrict, C.of_y, hT]
  rw [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply]
  exact congrArg j (LinearMap.congr_fun hp _)

private theorem Coordinates.isClosedEmbedding [t : TopologicalSpace ((fixedVectors e he).obj M)]
    (C : Coordinates e he M i) (hp : p ∘ₗ i = .id) (ht : t = .induced C.y inferInstance)
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (htr : t ≤ q * C.r) :
    IsClosedEmbedding fun x ↦ puncturedDiscToInterval hs hst htr ∘ C.y x := by
  refine isClosedEmbedding_puncturedDiscToInterval_comp ⟨⟨⟨ht⟩, fun x x' h ↦ ?_⟩, C.isClosed_range⟩
    (le_q_mul C.hr) C.hU C.hV hs hst htr
  have hi : Function.Injective i := Function.LeftInverse.injective (LinearMap.congr_fun hp)
  exact M.fixedVectorsι_injective e he (hi (by rw [← C.of_y, ← C.of_y, h]))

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
    (R := q * C'.r) (q_mul_pos C'.hr)
  have hy (x) : puncturedDiscRestrict hpow hπ hc hr' ∘ C'.y (g x) =
      T *ᵥ (puncturedDiscRestrict hpow hπ hc h ∘ C.y x) :=
    of_comp_injective hr <| by
      simp only [hT, of_comp_restrict, C'.of_y, hg, LinearMap.comp_apply]
  have hC : Continuous C.y := continuous_iff_le_induced.2 ht.le
  refine (C'.isClosedEmbedding hp' ht' hr le_rfl hr').isInducing.continuous_iff.2 ?_
  have : (fun x ↦ puncturedDiscToInterval hr le_rfl hr' ∘ C'.y x) ∘ g = fun x ↦
      puncturedDiscToInterval hr le_rfl le_rfl ∘
        (T *ᵥ (puncturedDiscRestrict hpow hπ hc h ∘ C.y x)) :=
    funext fun x ↦ by
      rw [← hy]
      exact funext fun k ↦ by simp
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
    (le_q_mul C.hr)).isEmbedding.t2Space

/-- **Linear maps act continuously on fixed vectors.** A map between the fixed vectors of two finite
projective Frobenius modules is continuous if it is induced by an `ℛ`-linear map `l`. The two
modules of fixed vectors can be over different coefficient rings, and `l` need not commute with the
Frobenius. -/
theorem continuous_of_fixedVectorsι_apply_eq {K' : Type*} [CommRing K']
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
  continuous_of_fixedVectorsι_apply_eq g.hom.f.hom (fixedVectorsι_map e he g)

instance : ContinuousConstSMul K ((fixedVectors e he).obj M) :=
  ⟨fun a ↦ continuous_of_fixedVectorsι_apply_eq (LinearMap.lsmul ℛ M.carrier (e a)) fun x ↦
    (M.fixedVectorsι e he).map_smulₛₗ a x⟩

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
  ⟨_, q_mul_pos C.hr, C.y, C.of_y, C.isClosedEmbedding hp (C.topology_eq hp)⟩

variable (e he) in
omit [Module.Finite ℛ M.carrier] [Module.Projective ℛ M.carrier] in
/-- **Equivalence of the norms on fixed vectors.** Let `i : M → ℛ^κ` be the inclusion of a direct
summand and `j : M → ℛ^κ'` any `ℛ`-linear map. The coordinates `y x` of `i x` and `y' x` of `j x`,
for all fixed vectors `x` of `M`, are defined on a common punctured disc with exponents in `(0, r]`.
For any two annuli in this disc, the norm of `y' x` on the second annulus is at most a constant
multiple of the norm of `y x` on the first one, for all `x`. For `j = i` this compares the norms for
two annuli, and if `j` is also the inclusion of a direct summand it compares the norms for two
presentations of `M`. -/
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
  have hy (x) : y x = puncturedDiscRestrict hpow hπ hc h ∘ C.y x := rfl
  refine ⟨r, hr, y, T.mulVecLin.toAddMonoidHom.comp y, fun x ↦ ?_, hT,
    fun hs hst htr hs' hst' htr' ↦ ?_⟩
  · rw [hy, of_comp_restrict, C.of_y]
  obtain ⟨B, hB⟩ := exists_forall_norm_puncturedDiscToInterval_le (le_q_mul C.hr) C.U C.V hs hst
    (htr.trans h) hs' hst' (htr'.trans h)
  refine ⟨‖T.map (puncturedDiscToInterval hs' hst' htr')‖ * B, fun x ↦ ?_⟩
  have hres {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (htr : t ≤ r) :
      puncturedDiscToInterval hs hst htr ∘ y x =
        puncturedDiscToInterval hs hst (htr.trans h) ∘ C.y x := funext fun k ↦ by simp [hy]
  rw [hres, mul_assoc]
  refine (norm_puncturedDiscToInterval_comp_mulVec_le _ _ _ T (y x)).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [hres]
  exact hB _ (C.hU x) (C.hV x)

end Topology

/-! ### The Banach space of fixed vectors -/

section Banach

variable {E : Type v} [NormedField E] [Algebra O E] [IsLocalization.Away π E]

private theorem addGroupNorm_eq_induced {G V : Type*} [AddCommGroup G] [NormedAddCommGroup V]
    [CompleteSpace V] {ρ : G →+ V} (hρ : IsClosed (Set.range ρ)) {α : ℝ} (hα : 0 < α)
    (N : AddGroupNorm G) (hN : ∀ x, N x = ‖ρ x‖ ^ α) :
    N.toNormedAddCommGroup.toUniformSpace.toTopologicalSpace = .induced ρ inferInstance ∧
      @CompleteSpace G N.toNormedAddCommGroup.toUniformSpace := by
  let _ := N.toNormedAddCommGroup
  have hdist (x y : G) : dist x y = dist (ρ x) (ρ y) ^ α := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact hN _
  have hind : IsUniformInducing ρ := Metric.isUniformInducing_iff.2
    ⟨Metric.uniformContinuous_iff.2 fun ε hε ↦ ⟨ε ^ α, Real.rpow_pos_of_pos hε α, fun x y h ↦
      (Real.rpow_lt_rpow_iff dist_nonneg hε.le hα).1 (hdist x y ▸ h)⟩,
    fun δ hδ ↦ ⟨δ ^ α⁻¹, Real.rpow_pos_of_pos hδ _, fun {x y} h ↦ by
      rw [hdist, ← Real.rpow_inv_rpow hδ.le hα.ne']
      exact Real.rpow_lt_rpow dist_nonneg h hα⟩⟩
  exact ⟨hind.isInducing.eq_induced,
    (completeSpace_iff_isComplete_range hind).2 hρ.isComplete⟩

/-- A closed embedding `ρ` of a topological group into an ultrametric Banach space pulls back every
positive power of the norm to an ultrametric norm. -/
private theorem exists_addGroupNorm_of_isClosedEmbedding {G V : Type*} [AddCommGroup G]
    [t : TopologicalSpace G] [NormedAddCommGroup V] [IsUltrametricDist V] [CompleteSpace V]
    {ρ : G →+ V} (hρ : IsClosedEmbedding ρ) {α : ℝ} (hα : 0 < α) :
    ∃ N : AddGroupNorm G, (∀ x, N x = ‖ρ x‖ ^ α) ∧ (∀ x y, N (x + y) ≤ max (N x) (N y)) ∧
      N.toNormedAddCommGroup.toUniformSpace.toTopologicalSpace = t ∧
        @CompleteSpace G N.toNormedAddCommGroup.toUniformSpace := by
  have hmax (x y : G) : ‖ρ (x + y)‖ ^ α ≤ max (‖ρ x‖ ^ α) (‖ρ y‖ ^ α) := by
    rw [map_add, ← (Real.monotoneOn_rpow_Ici_of_exponent_nonneg hα.le).map_max
      (norm_nonneg (ρ x)) (norm_nonneg (ρ y))]
    exact Real.rpow_le_rpow (norm_nonneg _) (IsUltrametricDist.norm_add_le_max _ _) hα.le
  let N : AddGroupNorm G :=
    { toFun x := ‖ρ x‖ ^ α
      map_zero' := by simp [hα.ne']
      add_le' x y := (hmax x y).trans (max_le_add_of_nonneg (by positivity) (by positivity))
      neg' x := by simp
      eq_zero_of_map_eq_zero' x hx := hρ.injective <| by
        simpa using (Real.rpow_eq_zero (norm_nonneg _) hα.ne').1 hx }
  obtain ⟨h₁, h₂⟩ := addGroupNorm_eq_induced hρ.isClosed_range hα N fun _ ↦ rfl
  exact ⟨N, fun _ ↦ rfl, hmax, h₁.trans hρ.isInducing.eq_induced.symm, h₂⟩

private theorem norm_algebraMap_self_mul_comp {r : ℝ} (hr : 0 < r)
    (v : κ → IntervalRing hpow hπ hc hr hr) :
    ‖fun k ↦ algebraMap O (IntervalRing hpow hπ hc hr hr) π * v k‖ = c * ‖v‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (mul_nonneg hc.1.le (norm_nonneg _))).2
    fun k ↦ ?_) ?_
  · rw [norm_algebraMap_self_mul_intervalRing]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ k) hc.1.le
  · rw [← le_div_iff₀' hc.1]
    refine (pi_norm_le_iff_of_nonneg (div_nonneg (norm_nonneg _) hc.1.le)).2 fun k ↦ ?_
    rw [le_div_iff₀' hc.1, ← norm_algebraMap_self_mul_intervalRing]
    exact norm_le_pi_norm (fun k ↦ algebraMap O (IntervalRing hpow hπ hc hr hr) π * v k) k

omit [Finite (ResidueField O)] [Fact (π ∈ nonZeroDivisors O)] in
/-- In a normed field `E = O[1/π]`, every nonzero element is a unit of `O` times a power of `π`. So
a function on an `E`-vector space that scales by `‖π‖` under `π` and does not increase under `O` is
homogeneous. -/
private theorem apply_smul_eq_norm_mul {V : Type*} [AddCommGroup V] [Module E V] {N : V → ℝ}
    (hE : ∀ a : O, ‖algebraMap O E a‖ ≤ 1) (hE' : ‖algebraMap O E π‖ < 1) (hN₀ : N 0 = 0)
    (hN : ∀ (a : O) x, N (algebraMap O E a • x) ≤ N x)
    (hN' : ∀ x, N (algebraMap O E π • x) = ‖algebraMap O E π‖ * N x) (a : E) (x : V) :
    N (a • x) = ‖a‖ * N x := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [hN₀]
  have hπ₀ : algebraMap O E π ≠ 0 := (IsLocalization.Away.algebraMap_isUnit π).ne_zero
  have hpow (n : ℕ) (x : V) : N (algebraMap O E π ^ n • x) = ‖algebraMap O E π‖ ^ n * N x := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_smul, hN', ih, pow_succ', mul_assoc]
  -- Units of `O` have norm one and preserve `N`.
  have hunit {u : O} (hu : IsUnit u) :
      ‖algebraMap O E u‖ = 1 ∧ ∀ x, N (algebraMap O E u • x) = N x := by
    obtain ⟨v, hv⟩ := hu.exists_left_inv
    have hv' : algebraMap O E v * algebraMap O E u = 1 := by rw [← map_mul, hv, map_one]
    refine ⟨(hE u).antisymm ?_, fun x ↦ (hN u x).antisymm ?_⟩
    · calc 1 = ‖algebraMap O E v‖ * ‖algebraMap O E u‖ := by rw [← norm_mul, hv', norm_one]
        _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) (hE v)
    · simpa [smul_smul, hv'] using hN v (algebraMap O E u • x)
  obtain ⟨m, b, hb⟩ := IsLocalization.Away.surj π a
  have hb₀ : algebraMap O E b ≠ 0 := hb ▸ mul_ne_zero ha (pow_ne_zero m hπ₀)
  have hfin : FiniteMultiplicity π b := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 hb₀) hE'
    refine ⟨n, fun ⟨d, hd⟩ ↦ hn.not_ge ?_⟩
    rw [hd, map_mul, map_pow, norm_mul, norm_pow, pow_succ, mul_assoc]
    exact mul_le_of_le_one_right (by positivity)
      ((mul_le_of_le_one_left (norm_nonneg _) hE'.le).trans (hE d))
  obtain ⟨u, hu, hπu⟩ := hfin.exists_eq_pow_mul_and_not_dvd
  obtain ⟨hu₁, hu₂⟩ := hunit (u := u) (by
    by_contra h
    rw [← mem_nonunits_iff, ← mem_maximalIdeal, (Fact.out : maximalIdeal O = Ideal.span {π}),
      Ideal.mem_span_singleton] at h
    exact hπu h)
  have h : N (algebraMap O E π ^ m • a • x) = ‖algebraMap O E π ^ m * a‖ * N x := by
    rw [smul_smul, mul_comm, hb, hu, map_mul, map_pow, mul_smul, hpow, hu₂, norm_mul, norm_pow, hu₁,
      mul_one]
  rw [hpow, norm_mul, norm_pow, mul_assoc] at h
  exact mul_left_cancel₀ (pow_ne_zero m (norm_ne_zero_iff.2 hπ₀)) h

variable {e : E →+* ExtendedRobbaRing hpow hπ hc}
  {he : ∀ a, RingHomClass.toRingHom (ExtendedRobbaRing.frobeniusEquiv hpow hπ hc) (e a) = e a}
  (M : FrobeniusModuleCat
    (RingHomClass.toRingHom (ExtendedRobbaRing.frobeniusEquiv hpow hπ hc)))
  [Module.Finite (ExtendedRobbaRing hpow hπ hc) M.carrier]
  [Module.Projective (ExtendedRobbaRing hpow hπ hc) M.carrier]

/-- **The Frobenius-fixed vectors form a Banach space over `E = O[1/π]`.** For every norm on the
field `E` with `‖a‖ ≤ 1` for `a` in `O` and `‖π‖ < 1`, the canonical topology on the fixed vectors
is defined by a complete ultrametric norm that is homogeneous for the norm of `E`. The hypothesis on
`e` says that it is the canonical map `IsLocalization.Away.lift`, whose image is fixed by the
Frobenius (`TauCeti.RamifiedWittVector.ExtendedRobbaRing.frobeniusEquiv_awayLift`). -/
theorem exists_addGroupNorm_fixedVectors
    (heO : ∀ a, e (algebraMap O E a) = algebraMap O (ExtendedRobbaRing hpow hπ hc) a)
    (hE : ∀ a : O, ‖algebraMap O E a‖ ≤ 1) (hE' : ‖algebraMap O E π‖ < 1) :
    ∃ N : AddGroupNorm ((fixedVectors e he).obj M),
      (∀ x y, N (x + y) ≤ max (N x) (N y)) ∧ (∀ (a : E) x, N (a • x) = ‖a‖ * N x) ∧
        N.toNormedAddCommGroup.toUniformSpace.toTopologicalSpace =
            instTopologicalSpaceFixedVectors e he M ∧
          @CompleteSpace _ N.toNormedAddCommGroup.toUniformSpace := by
  obtain ⟨n, i, p, hp⟩ := exists_presentation M
  obtain ⟨r, hr, y, hy, hemb⟩ := exists_isClosedEmbedding_fixedVectors (e := e) (he := he) hp
  have hemb := hemb hr le_rfl le_rfl
  let ρ : (fixedVectors e he).obj M →+ (Fin n → IntervalRing hpow hπ hc hr hr) :=
    ((puncturedDiscToInterval hr le_rfl le_rfl).toLinearMap.toAddMonoidHom.compLeft (Fin n)).comp y
  have hρ : IsClosedEmbedding ρ := hemb
  -- The norm of an annulus scales by `c` under `π`, so a power of it scales by `‖π‖`.
  have hπE : 0 < ‖algebraMap O E π‖ :=
    norm_pos_iff.2 (IsLocalization.Away.algebraMap_isUnit π).ne_zero
  have hα := Real.logb_pos_of_base_lt_one hc.1 hc.2 hπE hE'
  obtain ⟨N, hN, hmax, htop, hcomplete⟩ := exists_addGroupNorm_of_isClosedEmbedding hρ hα
  have hsmul (a : O) (x) : ρ (algebraMap O E a • x) =
      fun k ↦ algebraMap O (IntervalRing hpow hπ hc hr hr) a * ρ x k := by
    have hya : y (algebraMap O E a • x) = fun k ↦ algebraMap O (D r) a * y x k := by
      have h (x k) : of hpow hπ hc hr (y x k) = i (M.fixedVectorsι e he x) k := congrFun (hy x) k
      refine funext fun k ↦ of_injective hr ?_
      rw [h, map_smulₛₗ, map_smul, heO, map_mul, AlgHom.map_algebraMap, h, Pi.smul_apply,
        smul_eq_mul]
    exact funext fun k ↦ by
      simp only [hya, ρ, AddMonoidHom.comp_apply]
      simp [AlgHom.map_algebraMap]
  refine ⟨N, hmax, apply_smul_eq_norm_mul hE hE' (map_zero N) (fun a x ↦ ?_) (fun x ↦ ?_),
    htop, hcomplete⟩
  · rw [hN, hN, hsmul]
    refine Real.rpow_le_rpow (norm_nonneg _) ?_ hα.le
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k ↦ ?_
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (norm_algebraMap_intervalRing_le_one a)).trans (norm_le_pi_norm _ k))
  · rw [hN, hN, hsmul, norm_algebraMap_self_mul_comp, Real.mul_rpow hc.1.le (norm_nonneg _),
      Real.rpow_logb hc.1 hc.2.ne hπE]

/-- The fixed vectors form a topological vector space over the normed field `E = O[1/π]`. -/
theorem continuousSMul_fixedVectors
    (heO : ∀ a, e (algebraMap O E a) = algebraMap O (ExtendedRobbaRing hpow hπ hc) a)
    (hE : ∀ a : O, ‖algebraMap O E a‖ ≤ 1) : ContinuousSMul E ((fixedVectors e he).obj M) := by
  rcases (hE π).lt_or_eq with hE' | hE'
  · obtain ⟨N, -, hN, htop, -⟩ := exists_addGroupNorm_fixedVectors (he := he) M heO hE hE'
    rw [← htop]
    let _ := N.toNormedAddCommGroup
    let _ : NormedSpace E ((fixedVectors e he).obj M) := { norm_smul_le a x := (hN a x).le }
    infer_instance
  · -- If `‖π‖ = 1`, the norm of `E` is trivial.
    have h (a : E) : ‖a‖ ≤ 1 := by
      obtain ⟨m, b, hb⟩ := IsLocalization.Away.surj π a
      simpa [← hb, hE'] using hE b
    have : DiscreteTopology E := .of_forall_le_norm one_pos fun a ha ↦ by
      simpa using (one_le_inv₀ (norm_pos_iff.2 (inv_ne_zero ha))).2 (h a⁻¹)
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

/-- The invariants `Γ_0(M)` are the Frobenius-fixed vectors of `M`. -/
theorem twistedInvariants_zero : twistedInvariants e he M 0 = (fixedVectors e he).obj M := by
  rw [twistedInvariants, zpow_zero, inv_one, twist_one]

variable {M} {M' : FrobeniusModuleCat
  (RingHomClass.toRingHom (ExtendedRobbaRing.frobeniusEquiv hpow hπ hc))} (g : M ⟶ M')

/-- The map `Γ_n(M) → Γ_n(M')` induced by a morphism `M ⟶ M'` of Frobenius modules. -/
def twistedInvariantsMap : twistedInvariants e he M n ⟶ twistedInvariants e he M' n :=
  (fixedVectors e he).map ((twistFunctor _).map g)

/-- On twisted invariants, the map induced by a morphism `g` is `g`. -/
@[simp]
theorem twistedInvariantsι_twistedInvariantsMap (x : twistedInvariants e he M n) :
    twistedInvariantsι e he M' n (twistedInvariantsMap e he n g x) =
      g.hom.f (twistedInvariantsι e he M n x) := by
  refine (fixedVectorsι_map e he _ x).trans ?_
  rw [twistFunctor_map_hom_f]

@[simp]
theorem twistedInvariantsMap_id : twistedInvariantsMap e he n (𝟙 M) = 𝟙 _ :=
  (congrArg _ ((twistFunctor _).map_id M)).trans ((fixedVectors e he).map_id _)

@[simp, reassoc]
theorem twistedInvariantsMap_comp {M'' : FrobeniusModuleCat φ} (g' : M' ⟶ M'') :
    twistedInvariantsMap e he n (g ≫ g') =
      twistedInvariantsMap e he n g ≫ twistedInvariantsMap e he n g' :=
  (congrArg _ ((twistFunctor _).map_comp g g')).trans ((fixedVectors e he).map_comp _ _)

/-- **Morphisms of Frobenius modules act continuously on `Γ_n`.** -/
@[fun_prop]
theorem continuous_twistedInvariantsMap [Module.Finite ℛ M.carrier] [Module.Projective ℛ M.carrier]
    [Module.Finite ℛ M'.carrier] [Module.Projective ℛ M'.carrier] :
    Continuous (twistedInvariantsMap e he n g) :=
  continuous_of_fixedVectorsι_apply_eq (M := M.twist _) (M' := M'.twist _) g.hom.f.hom
    (twistedInvariantsι_twistedInvariantsMap e he n g)

end Twisted

end TauCeti.RamifiedWittVector
