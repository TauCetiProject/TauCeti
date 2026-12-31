/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Jacquet.CasselmanPairing.Map
import Mathlib.RingTheory.HopkinsLevitzki
import TauCeti.Algebra.Group.Subgroup.Normalizer
import TauCeti.RepresentationTheory.Smooth.Dual.Biduality

/-!
# Casselman's pairing between Jacquet modules

Let `ρ` be an admissible representation of `G` on `V` over a commutative Artinian ring, and let `N`,
`N'`, `φ : M → G` and the central element `a` of `M` be as in
`Representation.IntertwiningMap.casselmanMap`; in the main example `M N` and `M N'` are opposite
parabolic subgroups with common Levi factor `M`. Assume also that conjugation by the powers of
`φ(a)⁻¹` contracts every element of `N'` to the identity. Let `pr : V → W` and `pr' : V^∨ → W'` be
models of the Jacquet modules `V_N` and `(V^∨)_{N'}`, that is, surjective intertwining maps of
representations of `M` with kernels `V(N)` and `V^∨(N')`.

There is a unique pairing between `W` and `W'` with `⟨a ^ k (pr v), pr' l⟩ = l (φ(a) ^ k v)` for all
`v`, `l` and all large `k` (depending on `v` and `l`). It is invariant under `M`, and it identifies
`W'` with the smooth dual of `W`. It is nondegenerate when linear forms separate the points of `W`,
for instance when `W` is projective, and so always over a field. So the asymptotic behaviour of the
matrix coefficients of `V` is that of matrix coefficients of `V_N`.

## Main definitions

* `Representation.IntertwiningMap.casselmanEquiv`: the equivalence `(V^∨)_{N'} ≃ (V_N)^∨`.
* `Representation.IntertwiningMap.casselmanPairing`: Casselman's pairing.

## Main results

* `Representation.IntertwiningMap.eventually_casselmanPairing_apply_eq`,
  `Representation.IntertwiningMap.eq_casselmanPairing_of_forall_eventually`: the characterization of
  the pairing by matrix coefficients.
* `Representation.IntertwiningMap.exists_forall_casselmanPairing_apply_eq`: a uniform range on which
  the pairing computes matrix coefficients of vectors and forms fixed by a compact open contracting
  level of invertible pro-order.
* `Representation.IntertwiningMap.casselmanEquiv_eq_casselmanEquiv`,
  `Representation.IntertwiningMap.casselmanPairing_eq_casselmanPairing`: two central elements that
  each satisfy these hypotheses define the same equivalence and the same pairing.
* `Representation.IntertwiningMap.casselmanEquiv_naturality`,
  `Representation.IntertwiningMap.casselmanPairing_naturality`: naturality in `V`.
* `Representation.IntertwiningMap.nondegenerate_casselmanPairing`: nondegeneracy.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §4.2.
-/

public section

open Filter Topology Module

open TauCeti

namespace Representation.IntertwiningMap

variable {A G M V W W' : Type*} [CommRing A] [Group G] [Group M] [AddCommGroup V] [Module A V]
  [AddCommGroup W] [Module A W] [AddCommGroup W'] [Module A W'] {ρ : Representation A G V}
  {φ : M →* G} {J : Representation A M W} [TopologicalSpace G] {N N' : Subgroup G} {a : M}
  [SeparatelyContinuousMul G] [TopologicalSpace M]
  [SeparatelyContinuousMul M] [IsArtinianRing A] [IsAdmissible ρ]

variable (pr : IntertwiningMap (ρ.comp φ) J) (hsurj : Function.Surjective pr)
  (hker : LinearMap.ker pr.toLinearMap = Coinvariants.ker (ρ.comp N.subtype))
  (hφ : IsClosedEmbedding φ) (ha : a ∈ Subgroup.center M)
  (hl : HasCofinalContractingLevels A N N' φ a)
  (hN' : ∀ n' ∈ N', Tendsto (fun k : ℕ ↦ (φ a ^ k)⁻¹ * n' * φ a ^ k) atTop (𝓝 1))

variable {J' : Representation A M W'} (pr' : IntertwiningMap (ρ.smoothDual.comp φ) J')
  (hker' : LinearMap.ker pr'.toLinearMap =
    Coinvariants.ker (V := ρ.dual.smoothVectors.toSubmodule) (ρ.smoothDual.comp N'.subtype))

variable (hsurj' : Function.Surjective pr')

/-- **The opposite Jacquet module of the smooth dual is the smooth dual of the Jacquet module.** For
the models `W` of `V_N` and `W'` of `(V^∨)_{N'}`, the equivalence `W' ≃ W^∨` sends the class of a
smooth linear form `l` to `casselmanMap l`. -/
noncomputable def casselmanEquiv : J'.Equiv J.smoothDual :=
  have h : pr'.ker = (pr.casselmanMap hsurj hker hφ ha hl).ker :=
    Subrepresentation.toSubmodule_injective <| by
      rw [IntertwiningMap.ker_toSubmodule, IntertwiningMap.ker_toSubmodule,
        pr.ker_casselmanMap hsurj hker hφ ha hl hN' pr' hker']
  equivOfSurjectiveOfKerEq (V := ρ.dual.smoothVectors.toSubmodule)
    (W' := J.dual.smoothVectors.toSubmodule) pr'
    (pr.casselmanMap hsurj hker hφ ha hl) hsurj'
    (pr.casselmanMap_surjective hsurj hker hφ ha hl) h

/-- The equivalence `casselmanEquiv` sends the class of `l` to `casselmanMap l`. -/
@[simp↓]
theorem casselmanEquiv_apply (l : ρ.dual.smoothVectors.toSubmodule) :
    pr.casselmanEquiv hsurj hker hφ ha hl hN' pr' hker' hsurj' (pr' l) =
      pr.casselmanMap hsurj hker hφ ha hl l :=
  equivOfSurjectiveOfKerEq_apply _ _ _ _ _ l

/-- The inverse of `casselmanEquiv` sends `casselmanMap l` to the class of `l`. -/
@[simp]
theorem casselmanEquiv_symm_apply (l : ρ.dual.smoothVectors.toSubmodule) :
    (pr.casselmanEquiv hsurj hker hφ ha hl hN' pr' hker' hsurj').symm
      (pr.casselmanMap hsurj hker hφ ha hl l) = pr' l :=
  equivOfSurjectiveOfKerEq_symm_apply _ _ _ _ _ l

/-- The equivalence `casselmanEquiv` does not depend on the contracting element. -/
theorem casselmanEquiv_eq_casselmanEquiv {a' : M} (ha' : a' ∈ Subgroup.center M)
    (hl' : HasCofinalContractingLevels A N N' φ a')
    (hN'' : ∀ n' ∈ N', Tendsto (fun k : ℕ ↦ (φ a' ^ k)⁻¹ * n' * φ a' ^ k) atTop (𝓝 1)) :
    pr.casselmanEquiv hsurj hker hφ ha hl hN' pr' hker' hsurj' =
      pr.casselmanEquiv hsurj hker hφ ha' hl' hN'' pr' hker' hsurj' := by
  simp only [casselmanEquiv, pr.casselmanMap_eq_casselmanMap hsurj hker hφ ha hl ha' hl']

/-- **Casselman's pairing** between the Jacquet modules `W = V_N` and `W' = (V^∨)_{N'}`: the unique
pairing whose value at `a ^ k (pr v)` and `pr' l` is `l (φ(a) ^ k v)` for all `v` and `l` and all
large `k` (depending on `v` and `l`). -/
noncomputable def casselmanPairing : W →ₗ[A] W' →ₗ[A] A :=
  (J.dual.smoothVectors.toSubmodule.subtype ∘ₗ
    (pr.casselmanEquiv hsurj hker hφ ha hl hN' pr' hker' hsurj').toIntertwiningMap.toLinearMap).flip

/-- Casselman's pairing evaluates the smooth linear form `casselmanEquiv w'` at `w`. -/
theorem casselmanPairing_apply (w : W) (w' : W') :
    pr.casselmanPairing hsurj hker hφ ha hl hN' pr' hker' hsurj' w w' =
      (pr.casselmanEquiv hsurj hker hφ ha hl hN' pr' hker' hsurj' w' : Dual A W) w :=
  (rfl)

/-- Pairing with the class of `l` is the linear form `casselmanMap l`. -/
@[simp↓]
theorem casselmanPairing_apply_apply (w : W) (l : ρ.dual.smoothVectors.toSubmodule) :
    pr.casselmanPairing hsurj hker hφ ha hl hN' pr' hker' hsurj' w (pr' l) =
      (pr.casselmanMap hsurj hker hφ ha hl l : Dual A W) w := by
  rw [casselmanPairing_apply, casselmanEquiv_apply]

/-- **Casselman's pairing computes matrix coefficients asymptotically**: its value at
`a ^ k (pr v)` and `pr' l` is `l (φ(a) ^ k v)` for all large `k` (depending on `v` and `l`). -/
theorem eventually_casselmanPairing_apply_eq (v : V) (l : ρ.dual.smoothVectors.toSubmodule) :
    ∀ᶠ k : ℕ in atTop,
      pr.casselmanPairing hsurj hker hφ ha hl hN' pr' hker' hsurj' (J (a ^ k) (pr v)) (pr' l) =
        (l : Dual A V) (ρ (φ (a ^ k)) v) := by
  simpa using pr.eventually_casselmanMap_apply_eq hsurj hker hφ ha hl l v

/-- Let `K` be a compact open contracting level of pro-order invertible in `A`. There is one
exponent `c` such that Casselman's pairing computes the matrix coefficients at `a ^ c * b`, for all
vectors and smooth linear forms fixed by `K` and all `b` in `M` such that `b⁻¹` conjugates `φ⁻¹(K)`
into itself and `φ(b)⁻¹` conjugates `K ∩ N'` into `K`. -/
theorem exists_forall_casselmanPairing_apply_eq (K : OpenSubgroup G) (hKc : IsCompact (K : Set G))
    (hK : HasUnitProOrder A K) (hKl : K.toSubgroup.IsContractingLevel N N' φ a) :
    ∃ c : ℕ, ∀ b : M, (∀ m ∈ K.toSubgroup.comap φ, b⁻¹ * m * b ∈ K.toSubgroup.comap φ) →
      (∀ n' ∈ K.toSubgroup ⊓ N', (φ b)⁻¹ * n' * φ b ∈ K) →
      ∀ v : V, K.toSubgroup ≤ ρ.stabilizer v →
      ∀ l : ρ.dual.smoothVectors.toSubmodule, K.toSubgroup ≤ ρ.smoothDual.stabilizer l →
        pr.casselmanPairing hsurj hker hφ ha hl hN' pr' hker' hsurj' (J (a ^ c * b) (pr v))
          (pr' l) = (l : Dual A V) (ρ (φ (a ^ c * b)) v) := by
  obtain ⟨c, hc⟩ :=
    pr.exists_forall_casselmanMap_apply_eq hsurj hker hφ ha hl K hKc hK hKl
  refine ⟨c, fun b hb hbN v hv l hl' ↦ ?_⟩
  rw [casselmanPairing_apply_apply]
  exact hc b hb hbN l hl' v hv

/-- Let `K` be a compact open contracting level of pro-order invertible in `A`. There is one
exponent `c` such that Casselman's pairing computes the matrix coefficients at `a ^ c * b`, for all
vectors and smooth linear forms fixed by `K` and all central `b` in `M` such that `φ(b)⁻¹`
conjugates `K ∩ N'` into `K`. -/
theorem exists_forall_mem_center_casselmanPairing_apply_eq (K : OpenSubgroup G)
    (hKc : IsCompact (K : Set G)) (hK : HasUnitProOrder A K)
    (hKl : K.toSubgroup.IsContractingLevel N N' φ a) :
    ∃ c : ℕ, ∀ b ∈ Subgroup.center M, (∀ n' ∈ K.toSubgroup ⊓ N', (φ b)⁻¹ * n' * φ b ∈ K) →
      ∀ v : V, K.toSubgroup ≤ ρ.stabilizer v →
      ∀ l : ρ.dual.smoothVectors.toSubmodule, K.toSubgroup ≤ ρ.smoothDual.stabilizer l →
        pr.casselmanPairing hsurj hker hφ ha hl hN' pr' hker' hsurj' (J (a ^ c * b) (pr v))
          (pr' l) = (l : Dual A V) (ρ (φ (a ^ c * b)) v) :=
  (pr.exists_forall_casselmanPairing_apply_eq hsurj hker hφ ha hl hN' pr' hker' hsurj' K hKc hK
    hKl).imp fun _ hc b hb ↦
      hc b (Subgroup.inv_mul_mul_mem_of_mem_center hb)

/-- Casselman's pairing is the only pairing that computes matrix coefficients asymptotically. -/
theorem eq_casselmanPairing_of_forall_eventually {B : W →ₗ[A] W' →ₗ[A] A}
    (hB : ∀ (v : V) (l : ρ.dual.smoothVectors.toSubmodule), ∀ᶠ k : ℕ in atTop,
      B (J (a ^ k) (pr v)) (pr' l) = (l : Dual A V) (ρ (φ (a ^ k)) v)) :
    B = pr.casselmanPairing hsurj hker hφ ha hl hN' pr' hker' hsurj' := by
  refine LinearMap.flip_inj (LinearMap.ext fun w' ↦ ?_)
  obtain ⟨l, rfl⟩ := hsurj' w'
  refine pr.dual_ext_of_eventually_apply_eq hsurj hker.ge ha hl fun v ↦ ?_
  filter_upwards [hB v l, pr.eventually_casselmanPairing_apply_eq hsurj hker hφ ha hl hN' pr' hker'
    hsurj' v l] with k h₁ h₂
  rw [LinearMap.flip_apply, LinearMap.flip_apply, h₁, h₂]

/-- **Casselman's pairing does not depend on the contracting element.** If `N` and `N'` have
cofinally many contracting levels for `a` and cofinally many for `a'`, and the powers of `φ(a)⁻¹`
and those of `φ(a')⁻¹` contract `N'`, the two elements define the same pairing. -/
theorem casselmanPairing_eq_casselmanPairing {a' : M} (ha' : a' ∈ Subgroup.center M)
    (hl' : HasCofinalContractingLevels A N N' φ a')
    (hN'' : ∀ n' ∈ N', Tendsto (fun k : ℕ ↦ (φ a' ^ k)⁻¹ * n' * φ a' ^ k) atTop (𝓝 1)) :
    pr.casselmanPairing hsurj hker hφ ha hl hN' pr' hker' hsurj' =
      pr.casselmanPairing hsurj hker hφ ha' hl' hN'' pr' hker' hsurj' := by
  rw [casselmanPairing, casselmanPairing,
    pr.casselmanEquiv_eq_casselmanEquiv hsurj hker hφ ha hl hN' pr' hker' hsurj' ha' hl' hN'']

/-- **Casselman's pairing is invariant** under the Levi subgroup `M`. -/
@[simp↓]
theorem casselmanPairing_map_map (m : M) (w : W) (w' : W') :
    pr.casselmanPairing hsurj hker hφ ha hl hN' pr' hker' hsurj' (J m w) (J' m w') =
      pr.casselmanPairing hsurj hker hφ ha hl hN' pr' hker' hsurj' w w' := by
  let e := pr.casselmanEquiv hsurj hker hφ ha hl hN' pr' hker' hsurj'
  have h : e (J' m w') = J.smoothDual m (e w') := e.toIntertwiningMap.isIntertwining _ _ m w'
  rw [casselmanPairing_apply, casselmanPairing_apply, h, smoothDual_apply_coe, inv_self_apply]

section Naturality

variable {V₂ W₂ W₂' : Type*} [AddCommGroup V₂] [Module A V₂] [AddCommGroup W₂] [Module A W₂]
  [AddCommGroup W₂'] [Module A W₂'] {ρ₂ : Representation A G V₂} [IsAdmissible ρ₂]
  {J₂ : Representation A M W₂} {J₂' : Representation A M W₂'}
  (pr₂ : IntertwiningMap (ρ₂.comp φ) J₂) (hsurj₂ : Function.Surjective pr₂)
  (hker₂ : LinearMap.ker pr₂.toLinearMap = Coinvariants.ker (ρ₂.comp N.subtype))
  (pr₂' : IntertwiningMap (ρ₂.smoothDual.comp φ) J₂')
  (hker₂' : LinearMap.ker pr₂'.toLinearMap =
    Coinvariants.ker (V := ρ₂.dual.smoothVectors.toSubmodule) (ρ₂.smoothDual.comp N'.subtype))
  (hsurj₂' : Function.Surjective pr₂')
  (f : IntertwiningMap ρ ρ₂) (g : IntertwiningMap J J₂) (hfg : ∀ v, g (pr v) = pr₂ (f v))
  (g' : IntertwiningMap J₂' J') (hfg' : ∀ l, g' (pr₂' l) = pr' (f.smoothDualMap l))

include hfg hfg'

/-- **The equivalence `(V^∨)_{N'} ≃ (V_N)^∨` is natural in `V`.** Let `f : V → V₂` be an
intertwining map, and let `g` and `g'` be the maps induced by `f` and by its transpose on models of
the Jacquet modules. Then `casselmanEquiv` carries `g'` to the transpose of `g`. -/
theorem casselmanEquiv_naturality (w' : W₂') :
    pr.casselmanEquiv hsurj hker hφ ha hl hN' pr' hker' hsurj' (g' w') =
      g.smoothDualMap (pr₂.casselmanEquiv hsurj₂ hker₂ hφ ha hl hN' pr₂' hker₂' hsurj₂' w') := by
  obtain ⟨l, rfl⟩ := hsurj₂' w'
  rw [hfg', casselmanEquiv_apply, casselmanEquiv_apply,
    pr.casselmanMap_naturality hsurj hker hφ ha hl pr₂ hsurj₂ hker₂ f g hfg]

/-- **Casselman's pairing is natural in `V`.** Let `f : V → V₂` be an intertwining map. The maps `g`
and `g'` induced by `f` and by its transpose on models of the Jacquet modules are adjoint. -/
theorem casselmanPairing_naturality (w : W) (w' : W₂') :
    pr.casselmanPairing hsurj hker hφ ha hl hN' pr' hker' hsurj' w (g' w') =
      pr₂.casselmanPairing hsurj₂ hker₂ hφ ha hl hN' pr₂' hker₂' hsurj₂' (g w) w' := by
  rw [casselmanPairing_apply, casselmanPairing_apply,
    pr.casselmanEquiv_naturality hsurj hker hφ ha hl hN' pr' hker' hsurj' pr₂ hsurj₂ hker₂ pr₂'
      hker₂' hsurj₂' f g hfg g' hfg',
    coe_smoothDualMap_apply, LinearMap.dualMap_apply, toLinearMap_apply]

end Naturality

/-- An element of `(V^∨)_{N'}` that pairs to zero with all of `V_N` is zero. -/
theorem separatingRight_casselmanPairing :
    (pr.casselmanPairing hsurj hker hφ ha hl hN' pr' hker' hsurj').SeparatingRight := fun w' h ↦ by
  have h0 : pr.casselmanEquiv hsurj hker hφ ha hl hN' pr' hker' hsurj' w' = 0 :=
    Subtype.ext <| LinearMap.ext fun w ↦ by
      rw [← casselmanPairing_apply, h w, ZeroMemClass.coe_zero, LinearMap.zero_apply]
  exact (pr.casselmanEquiv hsurj hker hφ ha hl hN' pr' hker'
    hsurj').toLinearEquiv.map_eq_zero_iff.1 h0

/-- If linear forms separate the points of `V_N`, an element of `V_N` that pairs to zero with all of
`(V^∨)_{N'}` is zero. For projective `V_N` the hypothesis is `Module.eval_apply_injective`. -/
theorem separatingLeft_casselmanPairing (hW : Function.Injective (Dual.eval A W)) :
    (pr.casselmanPairing hsurj hker hφ ha hl hN' pr' hker' hsurj').SeparatingLeft := fun w h ↦ by
  have : IsSmooth (ρ.comp φ) := IsSmooth.comp hφ.continuous
  have : IsSmooth J := IsSmooth.of_surjective pr hsurj
  obtain ⟨_, hKc, hK, -⟩ :=
    hasCofinalUnitProOrder_iff.1 (hl.hasCofinalUnitProOrder.comap hφ) _ univ_mem
  refine J.smoothDualEval_injective_of_injective_eval hW hKc hK
    ((Subtype.ext (LinearMap.ext fun μ ↦ ?_)).trans (map_zero _).symm)
  obtain ⟨w', rfl⟩ :=
    (pr.casselmanEquiv hsurj hker hφ ha hl hN' pr' hker' hsurj').toLinearEquiv.surjective μ
  have h' := h w'
  rw [casselmanPairing_apply] at h'
  rw [ZeroMemClass.coe_zero, LinearMap.zero_apply]
  exact (smoothDualEval_apply_coe _ _).trans h'

/-- **Casselman's pairing is nondegenerate** if linear forms separate the points of `V_N`. For
projective `V_N`, for instance over a field, the hypothesis is `Module.eval_apply_injective`. -/
theorem nondegenerate_casselmanPairing (hW : Function.Injective (Dual.eval A W)) :
    (pr.casselmanPairing hsurj hker hφ ha hl hN' pr' hker' hsurj').Nondegenerate :=
  ⟨pr.separatingLeft_casselmanPairing hsurj hker hφ ha hl hN' pr' hker' hsurj' hW,
    pr.separatingRight_casselmanPairing hsurj hker hφ ha hl hN' pr' hker' hsurj'⟩

end Representation.IntertwiningMap
