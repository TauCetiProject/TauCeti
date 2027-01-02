/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Subgroup.IwahoriFactorization
public import TauCeti.LinearAlgebra.End.Stable
public import TauCeti.RepresentationTheory.Invariants
public import TauCeti.RepresentationTheory.Jacquet
public import TauCeti.RepresentationTheory.Smooth.UOperator.Basic

import Mathlib.RingTheory.Finiteness.Nilpotent
import TauCeti.Algebra.Group.Semiconj
import TauCeti.Data.Set.Function
import TauCeti.LinearAlgebra.End.Basic
import TauCeti.RepresentationTheory.Intertwining.Restriction
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic

/-!
# Invariants of a compact subgroup and the Jacquet module

Let `ρ` be a smooth representation of `G` on an `A`-module `V`, let `N` be a subgroup of `G`, and
let `φ : M → G` be a homomorphism whose image normalizes `N`, for instance the inclusion of a Levi
factor of a parabolic subgroup with unipotent radical `N`. Let `K` be a compact subgroup of `G` with
pro-order invertible in `A` that factors as `K = (K ∩ N) φ(K_M) L`, where `K_M = φ⁻¹(K)`. For an
Iwahori decomposition with respect to opposite parabolic subgroups, `L` is the intersection of `K`
with the opposite unipotent radical.

Let `a : M` normalize `K_M`, and suppose that conjugation by `φ a` maps `K ∩ N` into itself and
that some power of it carries any given element of `N` into `K ∩ N`, while conjugation by `(φ a)⁻¹`
maps `L` into itself and its powers shrink `L` to `1`. Put `U = e_K ∘ ρ(φ a)` on `V^K`. Then the
projection `pr : V → V_N` onto the Jacquet module satisfies the following.

* It maps `V^K` into `(V_N)^{K_M}`, and `pr (U v) = a (pr v)`.
* For `v ∈ V^K`, `pr v = 0` if and only if `U ^ k v = 0` for some `k`.
* For every `w ∈ (V_N)^{K_M}` some `a ^ k w` belongs to `pr (V^K)`.

So the direct limit of `V^K` along `U`, or along a unit multiple of `U`, is `(V_N)^{K_M}`. When the
operator is stable, `pr` maps its stable range bijectively onto `(V_N)^{K_M}`; for this it is enough
that `a⁻¹ K_M a ⊆ K_M`. The map
`V^K → (V_N)^{K_M}` itself need not be injective or surjective. If `K` is also open, the double
coset operator `[K φ(a) K]` is a unit multiple of `U`, so these statements hold for it.

The first results are stated for any surjective intertwining map `pr` with kernel `V(N)`, so that
they apply to every model of the Jacquet module.

## Main definitions

* `Representation.IntertwiningMap.iterateColimitEquiv`: the direct limit of `V^K` along a unit
  multiple of `U` is `(V_N)^{K_M}`.
* `Representation.doubleCosetIterateColimitEquiv`: for `K` compact open, the direct limit of
  `V^K` along `[K φ(a) K]` is `(V_N)^{K_M}`.

## Main results

* `Representation.isNilpotent_invariantsUOperator`: if `V^K` is finitely generated and contained in
  `V(N)`, the powers of `t` contract `N` into `K`, and `U_t ^ m = U_{t ^ m}` on `V^K` for all `m`,
  then `U_t` is nilpotent on `V^K`.
* `Representation.IntertwiningMap.map_uOperator_apply`,
  `Representation.IntertwiningMap.map_uOperator_apply_of_mem_positiveSubmonoid`,
  `Representation.IntertwiningMap.map_invariantsUOperator_pow_apply`: `pr (U v) = a (pr v)` and
  `pr (U ^ k v) = a ^ k (pr v)` on `V^K`.
* `Representation.IntertwiningMap.apply_eq_zero_iff_exists_invariantsUOperator_pow_apply_eq_zero`:
  the kernel of `pr` on `V^K`.
* `Representation.IntertwiningMap.exists_apply_eq_apply_pow_apply`: the image of `V^K` under `pr`.
* `Representation.IntertwiningMap.eventually_apply_uOperator_apply_eq`: if the conjugates
  `φ(t i)⁻¹ L φ(t i)` shrink to the identity, for instance for the powers of `a`, then for each
  `v ∈ V` eventually a given `φ⁻¹(K)`-invariant linear map on `V_N` has the same value at
  `pr (e_K (ρ(φ(t i)) v))` as at `t i (pr v)`.
* `Representation.IntertwiningMap.ker_invariantsComap_eq_iSup_ker_pow_of_eq_smul`,
  `Representation.IntertwiningMap.invariantsComap_surjective_of_eq_smul`,
  `Representation.IntertwiningMap.invariantsComap_domRestrict_bijective_of_isStable`: for a unit
  multiple `T` of `U`, the kernel of `pr` on `V^K` is the stable kernel of `T`, and `pr` maps `V^K`
  onto `(V_N)^{K_M}` if the ranges of the powers of `T` become constant, and the stable range of `T`
  bijectively if `T` is stable.
* `Representation.jacquetMk_invariantsComap_domRestrict_bijective_of_isStable`: for `K` compact open
  and a stable double coset operator, `pr` maps the stable range bijectively onto `(V_N)^{K_M}`.

## References

* J. Bernstein, *Second adjointness for representations of reductive `p`-adic groups* (1987),
  §5.1–5.3.
* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §4.1.
* J.-F. Dat, D. Helm, R. Kurinczuk and G. Moss, *Finiteness for Hecke algebras of `p`-adic groups*,
  §4.

`Representation.eventually_uOperator_apply_eq_zero_of_mem_coinvariantsKer`,
`Representation.IntertwiningMap.map_uOperator_apply_of_forall_apply_eq` and
`Representation.IntertwiningMap.map_uOperator_apply` are generalized from the `GL_m` proofs adapted
from `src/Lib/LocalGL/Iwahori/` in grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0,
Copyright 2026 Anthropic, PBC).
-/

public section

open Filter Topology

namespace Representation

variable {A G M V W : Type*} [CommRing A] [Group G] [Group M] [AddCommGroup V] [Module A V]
  [AddCommGroup W] [Module A W] {ρ : Representation A G V} {φ : M →* G} {J : Representation A M W}

variable [TopologicalSpace G] [SeparatelyContinuousMul G] [IsSmooth ρ]
  {N K : Subgroup G} [CompactSpace K] {L : Set G} {a : M}

/-- Let conjugation by `t ^ k` carry each element of `N` into `K` for all large `k`. Then every
vector in the span of the vectors `n v - v` with `n ∈ N` is killed by `e_K ∘ ρ(t ^ k)` for all
large `k`. -/
theorem eventually_uOperator_apply_eq_zero_of_mem_coinvariantsKer
    (hK : TauCeti.HasUnitProOrder A K) {t : G}
    (ht : ∀ n ∈ N, ∀ᶠ k : ℕ in atTop, t ^ k * n * (t ^ k)⁻¹ ∈ K) {v : V}
    (hv : v ∈ Coinvariants.ker (ρ.comp N.subtype)) :
    ∀ᶠ k : ℕ in atTop, ρ.uOperator K hK (t ^ k) v = 0 := by
  rw [Coinvariants.ker] at hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨n, y⟩, rfl⟩ := hx
    filter_upwards [ht n n.property] with k hk
    have h := LinearMap.congr_fun (ρ.uOperator_mul_left_of_mem K hK hk (t ^ k)) y
    rw [inv_mul_cancel_right, uOperator_apply, map_mul, mul_apply_eq_comp, ← uOperator_apply] at h
    rw [map_sub, sub_eq_zero]
    exact h
  | zero => simp
  | add x y _ _ hx hy =>
    filter_upwards [hx, hy] with k h₁ h₂
    rw [map_add, h₁, h₂, add_zero]
  | smul r x _ hx =>
    filter_upwards [hx] with k h
    rw [map_smul, h, smul_zero]

/-- **Contracting elements act nilpotently if the coinvariants vanish.** Suppose that `V^K` is
finitely generated and contained in the span `V(N)` of the vectors `n v - v` with `n ∈ N`, for
instance because the coinvariants `V_N` are zero. Suppose that conjugation by `t ^ m` carries each
element of `N` into `K` for all large `m`, and that the powers of `U_t` are the operators of the
powers of `t` (see `Representation.invariantsUOperator_pow` and `Representation.uOperatorHom`). Then
`U_t` is nilpotent on `V^K`. -/
theorem isNilpotent_invariantsUOperator [Module.Finite A (invariants (ρ.comp K.subtype))]
    (hK : TauCeti.HasUnitProOrder A K)
    (hN : invariants (ρ.comp K.subtype) ≤ Coinvariants.ker (ρ.comp N.subtype)) {t : G}
    (ht : ∀ n ∈ N, ∀ᶠ m : ℕ in atTop, t ^ m * n * (t ^ m)⁻¹ ∈ K)
    (hpow : ∀ m : ℕ, ρ.invariantsUOperator K hK t ^ m = ρ.invariantsUOperator K hK (t ^ m)) :
    IsNilpotent (ρ.invariantsUOperator K hK t) := by
  refine Module.End.isNilpotent_iff_of_finite.2 fun v ↦ ?_
  obtain ⟨m, hm⟩ :=
    (eventually_uOperator_apply_eq_zero_of_mem_coinvariantsKer hK ht (hN v.property)).exists
  exact ⟨m, Subtype.ext (by simpa [hpow] using hm)⟩

namespace IntertwiningMap

variable (pr : IntertwiningMap (ρ.comp φ) J)

/-- Let `K ⊆ N φ(φ⁻¹(K)) L`, let `a⁻¹` conjugate `φ⁻¹(K)` into itself, and let `pr` kill the vectors
`n v - v` with `n ∈ N`. If `v` is fixed by `φ(a)⁻¹ L φ(a)` and `pr v` is fixed by `φ⁻¹(K)`, then
`pr (e_K (ρ (φ a) v)) = J a (pr v)`. -/
theorem map_uOperator_apply_of_forall_apply_eq
    (hN : Coinvariants.ker (ρ.comp N.subtype) ≤ LinearMap.ker pr.toLinearMap)
    (hK : TauCeti.HasUnitProOrder A K)
    (hdec : ∀ c ∈ K, ∃ n ∈ N, ∃ m ∈ K.comap φ, ∃ l ∈ L, c = n * φ m * l)
    (ha : ∀ m ∈ K.comap φ, a⁻¹ * m * a ∈ K.comap φ) {v : V}
    (hv : pr v ∈ invariants (J.comp (K.comap φ).subtype))
    (hL : ∀ l ∈ L, ρ ((φ a)⁻¹ * l * φ a) v = v) :
    pr (ρ.uOperator K hK (φ a) v) = J a (pr v) := by
  rw [uOperator_apply, ← pr.apply_map_apply]
  refine ρ.map_smoothAverage_apply_of_exists_eq_mul hK hdec pr.toLinearMap hN (fun m hm ↦ ?_)
    fun l hl ↦ ?_
  · -- `a⁻¹ m a` belongs to `φ⁻¹(K)`, which fixes `pr v`.
    have h : J (a⁻¹ * m * a) (pr v) = pr v := hv ⟨_, ha m hm⟩
    calc pr (ρ (φ m) (ρ (φ a) v)) = J a (J (a⁻¹ * m * a) (pr v)) := by
          simp only [pr.apply_map_apply, map_mul, mul_apply_eq_comp, self_inv_apply]
      _ = pr (ρ (φ a) v) := by rw [h, pr.apply_map_apply]
  · calc ρ l (ρ (φ a) v) = ρ (φ a) (ρ ((φ a)⁻¹ * l * φ a) v) := by
          simp only [map_mul, mul_apply_eq_comp, self_inv_apply]
      _ = ρ (φ a) v := by rw [hL l hl]

/-- Let `K ⊆ N φ(φ⁻¹(K)) L`, let `a⁻¹` conjugate `φ⁻¹(K)` into itself, let `φ(a)⁻¹` conjugate `L`
into `K`, and let `pr` kill the vectors `n v - v` with `n ∈ N`. Then `pr` intertwines the operator
`U = e_K ∘ ρ(φ a)` on `V^K` with `J a`. -/
theorem map_uOperator_apply
    (hN : Coinvariants.ker (ρ.comp N.subtype) ≤ LinearMap.ker pr.toLinearMap)
    (hK : TauCeti.HasUnitProOrder A K)
    (hdec : ∀ c ∈ K, ∃ n ∈ N, ∃ m ∈ K.comap φ, ∃ l ∈ L, c = n * φ m * l)
    (ha : ∀ m ∈ K.comap φ, a⁻¹ * m * a ∈ K.comap φ)
    (hL : ∀ l ∈ L, (φ a)⁻¹ * l * φ a ∈ K) {v : V} (hv : v ∈ invariants (ρ.comp K.subtype)) :
    pr (ρ.uOperator K hK (φ a) v) = J a (pr v) := by
  have h := (pr.invariantsComap K ⟨v, hv⟩).property
  rw [coe_invariantsComap_apply] at h
  exact pr.map_uOperator_apply_of_forall_apply_eq hN hK hdec ha h fun l hl ↦ hv ⟨_, hL l hl⟩

/-- Let `K` have an Iwahori factorization with respect to `N`, `φ` and `N'`, let `a` be positive
with `a⁻¹ φ⁻¹(K) a ⊆ φ⁻¹(K)`, and let `pr` kill the vectors `n v - v` with `n ∈ N`. Then `pr`
intertwines the operator `U = e_K ∘ ρ(φ a)` on `V^K` with `J a`. -/
theorem map_uOperator_apply_of_mem_positiveSubmonoid {N' : Subgroup G}
    (hN : Coinvariants.ker (ρ.comp N.subtype) ≤ LinearMap.ker pr.toLinearMap)
    (hK : TauCeti.HasUnitProOrder A K) (hf : K.HasIwahoriFactorization N N' φ)
    (ha : a ∈ K.positiveSubmonoid N N' φ)
    (haK : ∀ m ∈ K.comap φ, a⁻¹ * m * a ∈ K.comap φ)
    {v : V} (hv : v ∈ invariants (ρ.comp K.subtype)) :
    pr (ρ.uOperator K hK (φ a) v) = J a (pr v) :=
  pr.map_uOperator_apply (L := (K ⊓ N' : Subgroup G)) hN hK
    (Subgroup.exists_mem_eq_mul hf.exists_eq_mul) haK
    (fun l hl ↦ ((Subgroup.mem_positiveSubmonoid_iff.1 ha).2 l hl).1) hv

/-- Under the hypotheses of `Representation.IntertwiningMap.map_uOperator_apply`, the map `pr`
intertwines the powers of `U = e_K ∘ ρ(φ a)` on `V^K` with the powers of `a`. -/
theorem map_invariantsUOperator_pow_apply
    (hN : Coinvariants.ker (ρ.comp N.subtype) ≤ LinearMap.ker pr.toLinearMap)
    (hK : TauCeti.HasUnitProOrder A K)
    (hdec : ∀ c ∈ K, ∃ n ∈ N, ∃ m ∈ K.comap φ, ∃ l ∈ L, c = n * φ m * l)
    (ha : ∀ m ∈ K.comap φ, a⁻¹ * m * a ∈ K.comap φ)
    (hL : ∀ l ∈ L, (φ a)⁻¹ * l * φ a ∈ K) (k : ℕ) (x : invariants (ρ.comp K.subtype)) :
    pr ((ρ.invariantsUOperator K hK (φ a) ^ k) x : V) = J (a ^ k) (pr x) := by
  have h : (pr.toLinearMap ∘ₗ Submodule.subtype _) ∘ₗ ρ.invariantsUOperator K hK (φ a) =
      J a ∘ₗ pr.toLinearMap ∘ₗ Submodule.subtype _ := LinearMap.ext fun y ↦ by
    simpa only [LinearMap.comp_apply, Submodule.subtype_apply, toLinearMap_apply,
      coe_invariantsUOperator_apply] using pr.map_uOperator_apply hN hK hdec ha hL y.property
  simpa only [LinearMap.comp_apply, Submodule.subtype_apply, toLinearMap_apply, map_pow] using
    (Module.End.pow_apply_of_comp_eq h k x).symm

/-- Let `K ⊆ N φ(φ⁻¹(K)) L`, let `t i` be elements of `M` such that the conjugates
`φ(t i)⁻¹ L φ(t i)` shrink to the identity, for instance the powers of an element whose inverse
contracts `L` uniformly, let `pr` kill the vectors `n v - v` with `n ∈ N`, and let `f` be a linear
map on `W` that is invariant under `φ⁻¹(K)`. Then for each `v ∈ V`, eventually averaging
`ρ(φ(t i)) v` over `K` does not change the value of `f ∘ pr`. -/
theorem eventually_apply_uOperator_apply_eq {X ι : Type*} [AddCommMonoid X] [Module A X]
    {l : Filter ι} {t : ι → M}
    (hN : Coinvariants.ker (ρ.comp N.subtype) ≤ LinearMap.ker pr.toLinearMap)
    (hK : TauCeti.HasUnitProOrder A K)
    (hdec : ∀ c ∈ K, ∃ n ∈ N, ∃ m ∈ K.comap φ, ∃ l ∈ L, c = n * φ m * l)
    (hcon : ∀ U ∈ 𝓝 (1 : G), ∀ᶠ i in l, ∀ x ∈ L, (φ (t i))⁻¹ * x * φ (t i) ∈ U)
    {f : W →ₗ[A] X} (hf : ∀ m ∈ K.comap φ, ∀ w, f (J m w) = f w) (v : V) :
    ∀ᶠ i in l, f (pr (ρ.uOperator K hK (φ (t i)) v)) = f (J (t i) (pr v)) := by
  filter_upwards [eventually_forall_apply_apply_eq (IsSmooth.isOpen_stabilizer (ρ := ρ) v) hcon]
    with i hi
  have h := ρ.map_smoothAverage_apply_of_exists_eq_mul hK hdec (f ∘ₗ pr.toLinearMap)
    (hN.trans (LinearMap.ker_le_ker_comp _ _))
    (fun m hm ↦ by simp only [LinearMap.comp_apply, toLinearMap_apply, pr.apply_map_apply,
      hf m hm]) hi
  simpa only [LinearMap.comp_apply, toLinearMap_apply, uOperator_apply,
    pr.apply_map_apply] using h

end IntertwiningMap

namespace IntertwiningMap

variable (pr : IntertwiningMap (ρ.comp φ) J)

/-- **The kernel of the projection on `V^K`.** Let `pr` have kernel `V(N)`, let `K` factor as
`(K ∩ N) φ(φ⁻¹(K)) L` with `L ⊆ K`, let conjugation by `a⁻¹` preserve `φ⁻¹(K)` and `L`, and let
conjugation by `φ a` preserve `K ∩ N` and carry each element of `N` into `K ∩ N` after some power.
Then a vector `v ∈ V^K` satisfies `pr v = 0` if and only if some power of `U = e_K ∘ ρ(φ a)`
kills it. -/
theorem apply_eq_zero_iff_exists_invariantsUOperator_pow_apply_eq_zero
    (hker : LinearMap.ker pr.toLinearMap = Coinvariants.ker (ρ.comp N.subtype))
    (hK : TauCeti.HasUnitProOrder A K)
    (hdec : ∀ c ∈ K, ∃ n ∈ K ⊓ N, ∃ m ∈ K.comap φ, ∃ l ∈ L, c = n * φ m * l) (hLK : L ⊆ K)
    (ha : ∀ m ∈ K.comap φ, a⁻¹ * m * a ∈ K.comap φ)
    (haN : ∀ n ∈ K ⊓ N, φ a * n * (φ a)⁻¹ ∈ K ⊓ N) (hL : ∀ l ∈ L, (φ a)⁻¹ * l * φ a ∈ L)
    (hexp : ∀ n ∈ N, ∃ k : ℕ, φ a ^ k * n * (φ a ^ k)⁻¹ ∈ K ⊓ N)
    (v : invariants (ρ.comp K.subtype)) :
    pr v = 0 ↔ ∃ k : ℕ, (ρ.invariantsUOperator K hK (φ a) ^ k) v = 0 := by
  constructor
  · intro hv
    have hv' : (v : V) ∈ Coinvariants.ker (ρ.comp N.subtype) := hker ▸ hv
    have hev : ∀ n ∈ N, ∀ᶠ k : ℕ in atTop, φ a ^ k * n * (φ a ^ k)⁻¹ ∈ K := fun n hn ↦
      let ⟨j, hj⟩ := hexp n hn
      (eventually_ge_atTop j).mono fun _ hk ↦
        (Subgroup.mem_inf.1 (Set.pow_mul_mul_inv_mem_of_le haN hk hj)).1
    obtain ⟨k, hk⟩ :=
      (eventually_uOperator_apply_eq_zero_of_mem_coinvariantsKer hK hev hv').exists
    have hpow := ρ.invariantsUOperator_pow K hK
      (fun k c hc ↦
        let ⟨n, hn, y, hcy, hy⟩ :=
          Subgroup.exists_eq_mul_forall_inv_pow_mul_mul_mem hdec hLK ha hL hc
        ⟨n, y, hcy, (Subgroup.mem_inf.1 (haN n hn)).1, hy k⟩) k
    exact ⟨k, Subtype.ext (by rw [hpow, coe_invariantsUOperator_apply, hk, ZeroMemClass.coe_zero])⟩
  · rintro ⟨k, hk⟩
    have h := pr.map_invariantsUOperator_pow_apply hker.ge hK
      (Subgroup.exists_mem_eq_mul hdec) ha (fun l hl ↦ hLK (hL l hl)) k v
    rw [hk, ZeroMemClass.coe_zero, map_zero] at h
    exact (J.apply_bijective (a ^ k)).1 (h.symm.trans (map_zero _).symm)

/-- **The image of the projection on `V^K`.** Let `pr` be surjective and kill the vectors `n v - v`
with `n ∈ N`, let `K ⊆ N φ(φ⁻¹(K)) L`, let `a⁻¹` conjugate `φ⁻¹(K)` into itself, and let every
neighbourhood of `1` contain `φ(a)⁻ᵏ L φ(a)ᵏ` for some `k`. Then for every `w` fixed by `φ⁻¹(K)`
some `J (a ^ k) w` is the image of a vector of `V^K`. -/
theorem exists_apply_eq_apply_pow_apply
    (hsurj : Function.Surjective pr)
    (hN : Coinvariants.ker (ρ.comp N.subtype) ≤ LinearMap.ker pr.toLinearMap)
    (hK : TauCeti.HasUnitProOrder A K)
    (hdec : ∀ c ∈ K, ∃ n ∈ N, ∃ m ∈ K.comap φ, ∃ l ∈ L, c = n * φ m * l)
    (ha : ∀ m ∈ K.comap φ, a⁻¹ * m * a ∈ K.comap φ)
    (hcon : ∀ U ∈ 𝓝 (1 : G), ∃ k : ℕ, ∀ l ∈ L, (φ a ^ k)⁻¹ * l * φ a ^ k ∈ U)
    {w : W} (hw : w ∈ invariants (J.comp (K.comap φ).subtype)) :
    ∃ k : ℕ, ∃ v ∈ invariants (ρ.comp K.subtype), pr v = J (a ^ k) w := by
  obtain ⟨v, rfl⟩ := hsurj w
  obtain ⟨k, hk⟩ := hcon _ ((IsSmooth.isOpen_stabilizer (ρ := ρ) v).mem_nhds (one_mem _))
  refine ⟨k, _, ρ.uOperator_apply_mem_invariants K hK (φ (a ^ k)) v,
    pr.map_uOperator_apply_of_forall_apply_eq hN hK hdec
      (Set.inv_pow_mul_mul_mem_of_forall (s := (K.comap φ : Set M)) ha k) hw fun l hl ↦ ?_⟩
  rw [map_pow]
  exact mem_stabilizer.1 (hk l hl)

/-- Under the hypotheses of `Representation.IntertwiningMap.exists_apply_eq_apply_pow_apply`, let
`S` be a multiple `c • J a` of the action of `a` on the vectors of `W` fixed by `φ⁻¹(K)`. Then some
power of `S` carries any given vector fixed by `φ⁻¹(K)` into the image of `V^K`. -/
theorem exists_pow_apply_mem_range_invariantsComap (hsurj : Function.Surjective pr)
    (hN : Coinvariants.ker (ρ.comp N.subtype) ≤ LinearMap.ker pr.toLinearMap)
    (hK : TauCeti.HasUnitProOrder A K)
    (hdec : ∀ c ∈ K, ∃ n ∈ N, ∃ m ∈ K.comap φ, ∃ l ∈ L, c = n * φ m * l)
    (ha : ∀ m ∈ K.comap φ, a⁻¹ * m * a ∈ K.comap φ)
    (hcon : ∀ U ∈ 𝓝 (1 : G), ∃ k : ℕ, ∀ l ∈ L, (φ a ^ k)⁻¹ * l * φ a ^ k ∈ U)
    {S : Module.End A (invariants (J.comp (K.comap φ).subtype))} {c : A}
    (hS : ∀ w, (S w : W) = c • J a w) (w : invariants (J.comp (K.comap φ).subtype)) :
    ∃ k : ℕ, (S ^ k) w ∈ LinearMap.range (pr.invariantsComap K) := by
  obtain ⟨k, v, hv, h⟩ := pr.exists_apply_eq_apply_pow_apply hsurj hN hK hdec ha hcon w.property
  have hpow : c ^ k • J (a ^ k) w = ((S ^ k) w : W) := by
    simpa [smul_pow] using Module.End.pow_apply_of_comp_eq (g₂ := c • J a)
      (LinearMap.ext hS : (Submodule.subtype _).comp S = (c • J a).comp (Submodule.subtype _)) k w
  exact ⟨k, c ^ k • ⟨v, hv⟩, Subtype.ext <| by
    rw [← hpow, ← h, coe_invariantsComap_apply, SetLike.val_smul, map_smul]⟩

/-! ### Stable operators -/

/-- **The kernel of the projection on `V^K`** is the stable kernel of a unit multiple `T` of
`U = e_K ∘ ρ(φ a)`, under the hypotheses of
`Representation.IntertwiningMap.apply_eq_zero_iff_exists_invariantsUOperator_pow_apply_eq_zero`. -/
theorem ker_invariantsComap_eq_iSup_ker_pow_of_eq_smul
    (hker : LinearMap.ker pr.toLinearMap = Coinvariants.ker (ρ.comp N.subtype))
    (hK : TauCeti.HasUnitProOrder A K)
    (hdec : ∀ c ∈ K, ∃ n ∈ K ⊓ N, ∃ m ∈ K.comap φ, ∃ l ∈ L, c = n * φ m * l) (hLK : L ⊆ K)
    (ha : ∀ m ∈ K.comap φ, a⁻¹ * m * a ∈ K.comap φ)
    (haN : ∀ n ∈ K ⊓ N, φ a * n * (φ a)⁻¹ ∈ K ⊓ N) (hL : ∀ l ∈ L, (φ a)⁻¹ * l * φ a ∈ L)
    (hexp : ∀ n ∈ N, ∃ k : ℕ, φ a ^ k * n * (φ a ^ k)⁻¹ ∈ K ⊓ N)
    {T : Module.End A (invariants (ρ.comp K.subtype))} {c : A}
    (hT : T = c • ρ.invariantsUOperator K hK (φ a)) (hc : IsUnit c) :
    LinearMap.ker (pr.invariantsComap K) = ⨆ n, LinearMap.ker (T ^ n) := by
  ext v
  have hmem : v ∈ ⨆ n, LinearMap.ker (T ^ n) ↔ ∃ n, v ∈ LinearMap.ker (T ^ n) :=
    Submodule.mem_iSup_of_directed _ T.iterateKer.monotone.directed_le
  rw [hmem, LinearMap.mem_ker, ← Subtype.val_inj, coe_invariantsComap_apply, ZeroMemClass.coe_zero,
    pr.apply_eq_zero_iff_exists_invariantsUOperator_pow_apply_eq_zero hker hK hdec hLK ha haN hL
      hexp]
  simp only [hT, smul_pow, LinearMap.mem_ker, LinearMap.smul_apply, (hc.pow _).smul_eq_zero]

/-- **Surjectivity of the projection on `V^K`.** Let `ρ` be smooth and `K` compact, of pro-order
invertible in `A`. Let `pr` be surjective and kill the vectors `n v - v` with `n ∈ N`, let
`K ⊆ N φ(φ⁻¹(K)) L`, let `a⁻¹` conjugate `φ⁻¹(K)` into itself and `L` into `K`, and let every
neighbourhood of `1` contain `φ(a)⁻ᵏ L φ(a)ᵏ` for some `k`. If the decreasing chain of the ranges of
the powers of a unit multiple `T` of `U = e_K ∘ ρ(φ a)` stops, then `pr` maps `V^K` onto the vectors
of `W` fixed by `φ⁻¹(K)`. -/
theorem invariantsComap_surjective_of_eq_smul (hsurj : Function.Surjective pr)
    (hN : Coinvariants.ker (ρ.comp N.subtype) ≤ LinearMap.ker pr.toLinearMap)
    (hK : TauCeti.HasUnitProOrder A K)
    (hdec : ∀ c ∈ K, ∃ n ∈ N, ∃ m ∈ K.comap φ, ∃ l ∈ L, c = n * φ m * l)
    (ha : ∀ m ∈ K.comap φ, a⁻¹ * m * a ∈ K.comap φ) (hL : ∀ l ∈ L, (φ a)⁻¹ * l * φ a ∈ K)
    (hcon : ∀ U ∈ 𝓝 (1 : G), ∃ k : ℕ, ∀ l ∈ L, (φ a ^ k)⁻¹ * l * φ a ^ k ∈ U)
    {T : Module.End A (invariants (ρ.comp K.subtype))} {c : A}
    (hT : T = c • ρ.invariantsUOperator K hK (φ a)) (hc : IsUnit c)
    (hrange : ∃ n, LinearMap.range (T ^ (n + 1)) = LinearMap.range (T ^ n)) :
    Function.Surjective (pr.invariantsComap K) := by
  -- `J a` maps the vectors fixed by `φ⁻¹(K)` to vectors fixed by the larger group `a φ⁻¹(K) a⁻¹`.
  have hJ (w : W) (hw : w ∈ invariants (J.comp (K.comap φ).subtype)) :
      J a w ∈ invariants (J.comp (K.comap φ).subtype) :=
    invariants_comp_subtype_antitone
      (fun m hm ↦ Subgroup.mem_map.2 ⟨_, ha m hm, by simp [mul_assoc]⟩)
      (J.map_invariants_comp_subtype a (K.comap φ) ▸ Submodule.mem_map_of_mem hw)
  let S := c • (J a).restrict hJ
  have hS (w : invariants (J.comp (K.comap φ).subtype)) : (S w : W) = c • J a w := by
    simp [S]
  refine Function.Semiconj.surjective_of_forall_exists_iterate_mem_range (T := T) (S := S)
    (fun v ↦ Subtype.ext ?_)
    (hrange.imp fun n hn ↦ by
      simpa only [LinearMap.coe_range, FunLike.coe_pow_eq_iterate] using SetLike.ext'_iff.1 hn)
    (fun v w h ↦ Subtype.ext <| (J.apply_bijective a).1 <| hc.smul_bijective.injective <| by
      simpa only [hS] using congrArg Subtype.val h)
    fun w ↦ by
      simpa only [pow_apply_eq_iterate, LinearMap.mem_range, Set.mem_range] using
        pr.exists_pow_apply_mem_range_invariantsComap hsurj hN hK hdec ha hcon hS w
  simp [hS, hT, pr.map_uOperator_apply hN hK hdec ha hL v.property]

/-- If the unit multiple `T` of `U = e_K ∘ ρ(φ a)` is stable on `V^K`, then `pr` maps the stable
range of `T` bijectively onto the vectors of `W` fixed by `φ⁻¹(K)`. The hypotheses are those of
`Representation.IntertwiningMap.iterateColimitEquiv`, except that `a` need not normalize `φ⁻¹(K)`:
it is enough that `a⁻¹` conjugates `φ⁻¹(K)` into itself. -/
theorem invariantsComap_domRestrict_bijective_of_isStable (hsurj : Function.Surjective pr)
    (hker : LinearMap.ker pr.toLinearMap = Coinvariants.ker (ρ.comp N.subtype))
    (hK : TauCeti.HasUnitProOrder A K)
    (hdec : ∀ c ∈ K, ∃ n ∈ K ⊓ N, ∃ m ∈ K.comap φ, ∃ l ∈ L, c = n * φ m * l) (hLK : L ⊆ K)
    (ha : ∀ m ∈ K.comap φ, a⁻¹ * m * a ∈ K.comap φ)
    (haN : ∀ n ∈ K ⊓ N, φ a * n * (φ a)⁻¹ ∈ K ⊓ N) (hL : ∀ l ∈ L, (φ a)⁻¹ * l * φ a ∈ L)
    (hexp : ∀ n ∈ N, ∃ k : ℕ, φ a ^ k * n * (φ a ^ k)⁻¹ ∈ K ⊓ N)
    (hcon : ∀ U ∈ 𝓝 (1 : G), ∃ k : ℕ, ∀ l ∈ L, (φ a ^ k)⁻¹ * l * φ a ^ k ∈ U)
    {T : Module.End A (invariants (ρ.comp K.subtype))} {c : A}
    (hT : T = c • ρ.invariantsUOperator K hK (φ a)) (hc : IsUnit c) (h : T.IsStable) :
    Function.Bijective ((pr.invariantsComap K).domRestrict (⨅ n, LinearMap.range (T ^ n))) := by
  have hcompl := h.isCompl_iSup_ker_pow_iInf_range_pow
  rw [← pr.ker_invariantsComap_eq_iSup_ker_pow_of_eq_smul hker hK hdec hLK ha haN hL hexp hT hc]
    at hcompl
  have hs := pr.invariantsComap_surjective_of_eq_smul hsurj hker.ge hK
    (Subgroup.exists_mem_eq_mul hdec) ha (fun l hl ↦ hLK (hL l hl)) hcon hT hc
    h.exists_range_pow_succ_eq
  exact ⟨LinearMap.injective_domRestrict_iff.2 hcompl.disjoint.symm,
    (LinearMap.surjective_domRestrict_iff hs).2 hcompl.codisjoint.symm⟩

/-! ### The colimit along the operator -/

/-- **The colimit of `V^K` is the invariants of the Jacquet module.** Let `pr : V → W` be a
surjective intertwining map with kernel `V(N)`, let `K` factor as `(K ∩ N) φ(φ⁻¹(K)) L` with
`L ⊆ K`, and let `a` normalize `φ⁻¹(K)`. Suppose that conjugation by `φ a` maps `K ∩ N` into itself
and carries each element of `N` into `K ∩ N` after some power, and that conjugation by `φ(a)⁻¹` maps
`L` into itself and carries it into any neighbourhood of `1` after some power. Then `pr` identifies
the direct limit of `V^K` along a unit multiple `T` of `U = e_K ∘ ρ(φ a)` with the vectors of `W`
fixed by `φ⁻¹(K)`. -/
noncomputable def iterateColimitEquiv (hsurj : Function.Surjective pr)
    (hker : LinearMap.ker pr.toLinearMap = Coinvariants.ker (ρ.comp N.subtype))
    (hK : TauCeti.HasUnitProOrder A K)
    (hdec : ∀ c ∈ K, ∃ n ∈ K ⊓ N, ∃ m ∈ K.comap φ, ∃ l ∈ L, c = n * φ m * l) (hLK : L ⊆ K)
    (ha : a ∈ Subgroup.normalizer (K.comap φ : Set M))
    (haN : ∀ n ∈ K ⊓ N, φ a * n * (φ a)⁻¹ ∈ K ⊓ N) (hL : ∀ l ∈ L, (φ a)⁻¹ * l * φ a ∈ L)
    (hexp : ∀ n ∈ N, ∃ k : ℕ, φ a ^ k * n * (φ a ^ k)⁻¹ ∈ K ⊓ N)
    (hcon : ∀ U ∈ 𝓝 (1 : G), ∃ k : ℕ, ∀ l ∈ L, (φ a ^ k)⁻¹ * l * φ a ^ k ∈ U)
    {T : Module.End A (invariants (ρ.comp K.subtype))} {c : A}
    (hT : T = c • ρ.invariantsUOperator K hK (φ a)) (hc : IsUnit c) :
    T.IterateColimit ≃ₗ[A] invariants (J.comp (K.comap φ).subtype) :=
  have ha' : ∀ m ∈ K.comap φ, a⁻¹ * m * a ∈ K.comap φ := fun m hm ↦
    (Subgroup.mem_normalizer_iff''.1 ha m).1 hm
  have hdec' := Subgroup.exists_mem_eq_mul hdec
  Module.End.IterateColimit.equivOfBijective (S := c • J.invariantsNormalizer ha)
    (pr.invariantsComap K)
    (by
      ext v
      simp [hT,
        pr.map_uOperator_apply hker.ge hK hdec' ha' (fun l hl ↦ hLK (hL l hl)) v.property])
    (hc.smul_bijective.comp (J.invariantsNormalizer_bijective ha))
    (fun x y h ↦ by
      have h' : pr ((x - y : invariants (ρ.comp K.subtype)) : V) = 0 := by
        simpa [sub_eq_zero] using congrArg Subtype.val h
      obtain ⟨k, hk⟩ := (pr.apply_eq_zero_iff_exists_invariantsUOperator_pow_apply_eq_zero hker hK
        hdec hLK ha' haN hL hexp _).1 h'
      refine ⟨k, sub_eq_zero.1 ?_⟩
      rw [← map_sub, hT, smul_pow, LinearMap.smul_apply, hk, smul_zero])
    (pr.exists_pow_apply_mem_range_invariantsComap (c := c) hsurj hker.ge hK hdec' ha' hcon
      fun w ↦ by simp)

section

variable (hsurj : Function.Surjective pr)
  (hker : LinearMap.ker pr.toLinearMap = Coinvariants.ker (ρ.comp N.subtype))
  (hK : TauCeti.HasUnitProOrder A K)
  (hdec : ∀ c ∈ K, ∃ n ∈ K ⊓ N, ∃ m ∈ K.comap φ, ∃ l ∈ L, c = n * φ m * l) (hLK : L ⊆ K)
  (ha : a ∈ Subgroup.normalizer (K.comap φ : Set M))
  (haN : ∀ n ∈ K ⊓ N, φ a * n * (φ a)⁻¹ ∈ K ⊓ N) (hL : ∀ l ∈ L, (φ a)⁻¹ * l * φ a ∈ L)
  (hexp : ∀ n ∈ N, ∃ k : ℕ, φ a ^ k * n * (φ a ^ k)⁻¹ ∈ K ⊓ N)
  (hcon : ∀ U ∈ 𝓝 (1 : G), ∃ k : ℕ, ∀ l ∈ L, (φ a ^ k)⁻¹ * l * φ a ^ k ∈ U)
  {T : Module.End A (invariants (ρ.comp K.subtype))} {c : A}
  (hT : T = c • ρ.invariantsUOperator K hK (φ a)) (hc : IsUnit c)

/-- Along the canonical map from `V^K`, the equivalence
`Representation.IntertwiningMap.iterateColimitEquiv` is the projection `pr`. -/
@[simp]
theorem iterateColimitEquiv_of (v : invariants (ρ.comp K.subtype)) :
    pr.iterateColimitEquiv hsurj hker hK hdec hLK ha haN hL hexp hcon hT hc
      (Module.End.IterateColimit.of T v) = pr.invariantsComap K v := by
  rw [iterateColimitEquiv, Module.End.IterateColimit.equivOfBijective_of]

/-- The equivalence `Representation.IntertwiningMap.iterateColimitEquiv` sends the class of `v` in
the `n`-th stage to the element `w` with `c ^ n • (J a ^ n) w = pr v`. -/
@[simp]
theorem pow_smul_pow_apply_iterateColimitEquiv_mk (n : ℕ) (v : invariants (ρ.comp K.subtype)) :
    c ^ n • (J a ^ n) (pr.iterateColimitEquiv hsurj hker hK hdec hLK ha haN hL hexp hcon hT hc
      (Module.End.IterateColimit.mk T n v)) = pr v := by
  have h : ((c • J.invariantsNormalizer ha) ^ n)
      (pr.iterateColimitEquiv hsurj hker hK hdec hLK ha haN hL hexp hcon hT hc
        (Module.End.IterateColimit.mk T n v)) = pr.invariantsComap K v := by
    rw [iterateColimitEquiv, Module.End.IterateColimit.pow_apply_equivOfBijective_mk]
  rw [smul_pow, LinearMap.smul_apply] at h
  simpa using congrArg Subtype.val h

end

end IntertwiningMap

/-! ### The Jacquet module of a subgroup `P` with normal subgroup `N` -/

section Jacquet

variable {P : Subgroup G} (N : Subgroup P) [N.Normal] (φ : M →* P) (ρ)

variable (hK : TauCeti.HasUnitProOrder A K) (hKo : IsOpen (K : Set G))
  (hdec : ∀ c ∈ K, ∃ n ∈ K ⊓ N.map P.subtype, ∃ m ∈ K.comap (P.subtype.comp φ), ∃ l ∈ L,
    c = n * φ m * l)
  (hLK : L ⊆ K) (ha : a ∈ Subgroup.normalizer (K.comap (P.subtype.comp φ) : Set M))
  (haN : ∀ n ∈ K ⊓ N.map P.subtype, φ a * n * (φ a : G)⁻¹ ∈ K ⊓ N.map P.subtype)
  (hL : ∀ l ∈ L, (φ a : G)⁻¹ * l * φ a ∈ L)
  (hexp : ∀ n ∈ N.map P.subtype, ∃ k : ℕ,
    (φ a : G) ^ k * n * ((φ a : G) ^ k)⁻¹ ∈ K ⊓ N.map P.subtype)
  (hcon : ∀ U ∈ 𝓝 (1 : G), ∃ k : ℕ, ∀ l ∈ L, ((φ a : G) ^ k)⁻¹ * l * (φ a : G) ^ k ∈ U)

/-- **The direct limit along a contracting double coset operator is the Levi invariants of the
Jacquet module.** Let `K` be a compact open subgroup of `G` with invertible pro-order that factors
as `(K ∩ N) K_M L` with `L ⊆ K`, where `K_M` is the preimage of `K` in `M`, and let `a : M`
normalize `K_M`. Suppose that conjugation by `a` maps `K ∩ N` into itself and carries each element
of `N` into `K ∩ N` after some power, and that conjugation by `a⁻¹` maps `L` into itself and
carries it into any neighbourhood of `1` after some power. Then the direct limit of `V^K` along `[K
a K]` is `(V_N)^{K_M}`. -/
noncomputable def doubleCosetIterateColimitEquiv :
    (ρ.invariantsDoubleCosetOperator K (φ a : G)).IterateColimit ≃ₗ[A]
      invariants (((toCoinvariants (ρ.comp P.subtype) N).comp φ).comp
        (K.comap (P.subtype.comp φ)).subtype) :=
  (ρ.jacquetMk N φ).iterateColimitEquiv (ρ.jacquetMk_surjective N φ) (ρ.ker_jacquetMk N φ) hK hdec
    hLK ha haN hL hexp hcon
    (ρ.invariantsDoubleCosetOperator_eq_relIndex_smul_invariantsUOperator K hK
      (K.isOpen_conjAct_smul_subgroupOf hKo _))
    (hK.isUnit_index (K.isOpen_conjAct_smul_subgroupOf hKo _))

/-- Along the canonical map from `V^K`, the equivalence
`Representation.doubleCosetIterateColimitEquiv` is the projection onto the Jacquet module. -/
@[simp]
theorem doubleCosetIterateColimitEquiv_of (v : invariants (ρ.comp K.subtype)) :
    ρ.doubleCosetIterateColimitEquiv N φ hK hKo hdec hLK ha haN hL hexp hcon
      (Module.End.IterateColimit.of _ v) = (ρ.jacquetMk N φ).invariantsComap K v := by
  rw [doubleCosetIterateColimitEquiv]
  exact (ρ.jacquetMk N φ).iterateColimitEquiv_of _ _ _ _ _ _ _ _ _ _ _ _ v

open Pointwise in
/-- The equivalence `Representation.doubleCosetIterateColimitEquiv` sends the class of `v` in the
`n`-th stage to the element `w` such that `[K : K ∩ a K a⁻¹] ^ n • a ^ n w` is the class of `v` in
the Jacquet module. -/
@[simp]
theorem relIndex_pow_smul_pow_apply_doubleCosetIterateColimitEquiv_mk (n : ℕ)
    (v : invariants (ρ.comp K.subtype)) :
    ((ConjAct.toConjAct (φ a : G) • K).relIndex K : A) ^ n •
      (toCoinvariants (ρ.comp P.subtype) N (φ a) ^ n)
        (ρ.doubleCosetIterateColimitEquiv N φ hK hKo hdec hLK ha haN hL hexp hcon
          (Module.End.IterateColimit.mk _ n v)) =
      Coinvariants.mk ((ρ.comp P.subtype).comp N.subtype) (v : V) := by
  have h := (ρ.jacquetMk N φ).pow_smul_pow_apply_iterateColimitEquiv_mk
    (T := ρ.invariantsDoubleCosetOperator K (φ a : G)) (ρ.jacquetMk_surjective N φ)
    (ρ.ker_jacquetMk N φ) hK hdec hLK ha haN hL hexp hcon
    (ρ.invariantsDoubleCosetOperator_eq_relIndex_smul_invariantsUOperator K hK
      (K.isOpen_conjAct_smul_subgroupOf hKo _))
    (hK.isUnit_index (K.isOpen_conjAct_smul_subgroupOf hKo _)) n v
  rw [jacquetMk_apply] at h
  rw [doubleCosetIterateColimitEquiv]
  exact h

omit ha in
include hK hKo hdec hLK haN hL hexp hcon in
/-- If `[K a K]` is stable on `V^K`, the projection onto the Jacquet module maps its stable range
bijectively onto `(V_N)^{K_M}`, under the hypotheses of
`Representation.doubleCosetIterateColimitEquiv`, where instead of normalizing `K_M` it is enough
that `a⁻¹` conjugates `K_M` into itself. -/
theorem jacquetMk_invariantsComap_domRestrict_bijective_of_isStable
    (ha : ∀ m ∈ K.comap (P.subtype.comp φ), a⁻¹ * m * a ∈ K.comap (P.subtype.comp φ))
    (h : (ρ.invariantsDoubleCosetOperator K (φ a : G)).IsStable) :
    Function.Bijective (((ρ.jacquetMk N φ).invariantsComap K).domRestrict
      (⨅ n, LinearMap.range (ρ.invariantsDoubleCosetOperator K (φ a : G) ^ n))) :=
  (ρ.jacquetMk N φ).invariantsComap_domRestrict_bijective_of_isStable
    (ρ.jacquetMk_surjective N φ) (ρ.ker_jacquetMk N φ) hK hdec hLK ha haN hL hexp hcon
    (ρ.invariantsDoubleCosetOperator_eq_relIndex_smul_invariantsUOperator K hK
      (K.isOpen_conjAct_smul_subgroupOf hKo _))
    (hK.isUnit_index (K.isOpen_conjAct_smul_subgroupOf hKo _)) h

end Jacquet

end Representation
