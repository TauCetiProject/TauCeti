/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.End.Stable
public import TauCeti.RepresentationTheory.Invariants
public import TauCeti.RepresentationTheory.Jacquet
public import TauCeti.RepresentationTheory.Smooth.UOperator.Basic
public import TauCeti.Topology.Algebra.Group.ContractingLevel

import TauCeti.Algebra.Group.Semiconj
import TauCeti.Algebra.Group.Subgroup.OrderedProduct
import TauCeti.LinearAlgebra.End.Basic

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
operator is stable, `pr` maps its stable range bijectively onto `(V_N)^{K_M}`. The map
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

* `Representation.IntertwiningMap.map_uOperator_apply`,
  `Representation.IntertwiningMap.map_invariantsUOperator_pow_apply`: `pr (U v) = a (pr v)` and
  `pr (U ^ k v) = a ^ k (pr v)` on `V^K`.
* `Representation.IntertwiningMap.apply_eq_zero_iff_exists_invariantsUOperator_pow_apply_eq_zero`:
  the kernel of `pr` on `V^K`.
* `Representation.IntertwiningMap.exists_apply_eq_apply_pow_apply`: the image of `V^K` under `pr`.
* `Representation.invariantsUOperator_pow_of_isContractingLevel`,
  `Representation.eventually_exists_invariantsUOperator_pow_apply_eq_of_isContractingLevel`,
  `Representation.IntertwiningMap.map_invariantsUOperator_pow_apply_of_isContractingLevel`: the
  powers of `U` for a contracting level `K` (`Subgroup.IsContractingLevel`), and their images
  under `pr`.
* `Representation.IntertwiningMap.eventually_apply_uOperator_pow_apply_eq_of_isContractingLevel`:
  for a contracting level `K` and large `k`, a `φ⁻¹(K)`-invariant linear map on `V_N` has the same
  value at `pr (e_K (ρ(φ(a) ^ k) v))` as at `a ^ k (pr v)`, for every `v` in `V`.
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

variable (ρ) in
/-- Let `K` factor as `N φ(φ⁻¹(K)) L`, and let `f` be a linear map that kills the vectors `n y - y`
with `n ∈ N`. If `f (ρ (φ m) v) = f v` for `m ∈ φ⁻¹(K)` and `L` fixes `v`, then averaging `v` over
`K` does not change the value of `f`. -/
theorem map_smoothAverage_apply_of_exists_eq_mul {W' : Type*} [AddCommGroup W'] [Module A W']
    (hK : TauCeti.HasUnitProOrder A K)
    (hdec : ∀ c ∈ K, ∃ n ∈ N, ∃ m ∈ K.comap φ, ∃ l ∈ L, c = n * φ m * l) (f : V →ₗ[A] W')
    (hN : Coinvariants.ker (ρ.comp N.subtype) ≤ LinearMap.ker f) {v : V}
    (hM : ∀ m ∈ K.comap φ, f (ρ (φ m) v) = f v) (hL : ∀ l ∈ L, ρ l v = v) :
    f (smoothAverage (ρ.comp K.subtype) hK v) = f v := by
  refine map_smoothAverage_of_forall_apply_eq (ρ.comp K.subtype) hK f fun c ↦ ?_
  obtain ⟨n, hn, m, hm, l, hl, hc⟩ := hdec c c.property
  have hker : f (ρ n (ρ (φ m) v)) = f (ρ (φ m) v) := by
    rw [← sub_eq_zero, ← map_sub]
    exact hN (Coinvariants.sub_mem_ker (ρ := ρ.comp N.subtype) ⟨n, hn⟩ _)
  calc f ((ρ.comp K.subtype) c v) = f (ρ n (ρ (φ m) (ρ l v))) := by
        simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, hc, map_mul, mul_apply_eq_comp]
    _ = f v := by rw [hL l hl, hker, hM m hm]

namespace IntertwiningMap

variable (pr : IntertwiningMap (ρ.comp φ) J)

/-- Let `K` factor as `N φ(φ⁻¹(K)) L`, let `a⁻¹` conjugate `φ⁻¹(K)` into itself, and let `pr` kill
the vectors `n v - v` with `n ∈ N`. If `v` is fixed by `φ(a)⁻¹ L φ(a)` and `pr v` is fixed by
`φ⁻¹(K)`, then `pr (e_K (ρ (φ a) v)) = J a (pr v)`. -/
theorem map_uOperator_apply_of_forall_apply_eq
    (hN : Coinvariants.ker (ρ.comp N.subtype) ≤ LinearMap.ker pr.toLinearMap)
    (hK : TauCeti.HasUnitProOrder A K)
    (hdec : ∀ c ∈ K, ∃ n ∈ N, ∃ m ∈ K.comap φ, ∃ l ∈ L, c = n * φ m * l)
    (ha : ∀ m ∈ K.comap φ, a⁻¹ * m * a ∈ K.comap φ) {v : V}
    (hv : pr v ∈ invariants (J.comp (K.comap φ).subtype))
    (hL : ∀ l ∈ L, ρ ((φ a)⁻¹ * l * φ a) v = v) :
    pr (ρ.uOperator K hK (φ a) v) = J a (pr v) := by
  have hpr (m : M) (x : V) : pr (ρ (φ m) x) = J m (pr x) :=
    IntertwiningMap.isIntertwining _ _ pr m x
  rw [uOperator_apply, ← hpr]
  refine ρ.map_smoothAverage_apply_of_exists_eq_mul hK hdec pr.toLinearMap hN (fun m hm ↦ ?_)
    fun l hl ↦ ?_
  · -- `a⁻¹ m a` belongs to `φ⁻¹(K)`, which fixes `pr v`.
    have h : J (a⁻¹ * m * a) (pr v) = pr v := hv ⟨_, ha m hm⟩
    calc pr (ρ (φ m) (ρ (φ a) v)) = J a (J (a⁻¹ * m * a) (pr v)) := by
          simp only [hpr, map_mul, mul_apply_eq_comp, self_inv_apply]
      _ = pr (ρ (φ a) v) := by rw [h, hpr]
  · calc ρ l (ρ (φ a) v) = ρ (φ a) (ρ ((φ a)⁻¹ * l * φ a) v) := by
          simp only [map_mul, mul_apply_eq_comp, self_inv_apply]
      _ = ρ (φ a) v := by rw [hL l hl]

/-- Let `K` factor as `N φ(φ⁻¹(K)) L`, let `a⁻¹` conjugate `φ⁻¹(K)` into itself, let `φ(a)⁻¹`
conjugate `L` into `K`, and let `pr` kill the vectors `n v - v` with `n ∈ N`. Then `pr` intertwines
the operator `U = e_K ∘ ρ(φ a)` on `V^K` with `J a`. -/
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
      (Subgroup.exists_eq_mul_forall_inv_pow_conj_mem hdec hLK ha haN hL) k
    exact ⟨k, Subtype.ext (by rw [hpow, coe_invariantsUOperator_apply, hk, ZeroMemClass.coe_zero])⟩
  · rintro ⟨k, hk⟩
    have h := pr.map_invariantsUOperator_pow_apply hker.ge hK
      (fun c hc ↦ (hdec c hc).imp fun _ ↦ And.imp_left fun hn ↦ (Subgroup.mem_inf.1 hn).2) ha
      (fun l hl ↦ hLK (hL l hl)) k v
    rw [hk, ZeroMemClass.coe_zero, map_zero] at h
    exact (J.apply_bijective (a ^ k)).1 (h.symm.trans (map_zero _).symm)

/-- **The image of the projection on `V^K`.** Let `pr` be surjective and kill the vectors `n v - v`
with `n ∈ N`, let `K` factor as `N φ(φ⁻¹(K)) L`, let `a⁻¹` conjugate `φ⁻¹(K)` into itself, and let
every neighbourhood of `1` contain `φ(a)⁻ᵏ L φ(a)ᵏ` for some `k`. Then for every `w` fixed by
`φ⁻¹(K)` some `J (a ^ k) w` is the image of a vector of `V^K`. -/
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
    {T : Module.End A (invariants (ρ.comp K.subtype))} (c : Aˣ)
    (hT : T = c • ρ.invariantsUOperator K hK (φ a)) :
    T.IterateColimit ≃ₗ[A] invariants (J.comp (K.comap φ).subtype) :=
  have ha' : ∀ m ∈ K.comap φ, a⁻¹ * m * a ∈ K.comap φ := fun m hm ↦
    (Subgroup.mem_normalizer_iff''.1 ha m).1 hm
  have hdec' : ∀ c ∈ K, ∃ n ∈ N, ∃ m ∈ K.comap φ, ∃ l ∈ L, c = n * φ m * l := fun c hc ↦
    (hdec c hc).imp fun _ ↦ And.imp_left fun hn ↦ (Subgroup.mem_inf.1 hn).2
  Module.End.IterateColimit.equivOfBijective (S := c • J.invariantsNormalizer ha)
    (pr.invariantsComap K)
    (by
      ext v
      simp [hT, Units.smul_def,
        pr.map_uOperator_apply hker.ge hK hdec' ha' (fun l hl ↦ hLK (hL l hl)) v.property])
    ((MulAction.bijective c).comp (J.invariantsNormalizer_bijective ha))
    (fun x y h ↦ by
      have h' : pr ((x - y : invariants (ρ.comp K.subtype)) : V) = 0 := by
        simpa [sub_eq_zero] using congrArg Subtype.val h
      obtain ⟨k, hk⟩ := (pr.apply_eq_zero_iff_exists_invariantsUOperator_pow_apply_eq_zero hker hK
        hdec hLK ha' haN hL hexp _).1 h'
      refine ⟨k, sub_eq_zero.1 ?_⟩
      rw [← map_sub, hT, smul_pow, LinearMap.smul_apply, hk, smul_zero])
    (fun w ↦ by
      obtain ⟨k, v, hv, h⟩ :=
        pr.exists_apply_eq_apply_pow_apply hsurj hker.ge hK hdec' ha' hcon w.property
      refine ⟨k, c ^ k • ⟨v, hv⟩, Subtype.ext ?_⟩
      rw [smul_pow, LinearMap.smul_apply]
      simp only [Units.smul_def, SetLike.val_smul, map_smul, coe_invariantsComap_apply,
        coe_invariantsNormalizer_pow_apply, h])

section

variable (hsurj : Function.Surjective pr)
  (hker : LinearMap.ker pr.toLinearMap = Coinvariants.ker (ρ.comp N.subtype))
  (hK : TauCeti.HasUnitProOrder A K)
  (hdec : ∀ c ∈ K, ∃ n ∈ K ⊓ N, ∃ m ∈ K.comap φ, ∃ l ∈ L, c = n * φ m * l) (hLK : L ⊆ K)
  (ha : a ∈ Subgroup.normalizer (K.comap φ : Set M))
  (haN : ∀ n ∈ K ⊓ N, φ a * n * (φ a)⁻¹ ∈ K ⊓ N) (hL : ∀ l ∈ L, (φ a)⁻¹ * l * φ a ∈ L)
  (hexp : ∀ n ∈ N, ∃ k : ℕ, φ a ^ k * n * (φ a ^ k)⁻¹ ∈ K ⊓ N)
  (hcon : ∀ U ∈ 𝓝 (1 : G), ∃ k : ℕ, ∀ l ∈ L, (φ a ^ k)⁻¹ * l * φ a ^ k ∈ U)
  {T : Module.End A (invariants (ρ.comp K.subtype))} (c : Aˣ)
  (hT : T = c • ρ.invariantsUOperator K hK (φ a))

/-- Along the canonical map from `V^K`, the equivalence
`Representation.IntertwiningMap.iterateColimitEquiv` is the projection `pr`. -/
@[simp]
theorem iterateColimitEquiv_of (v : invariants (ρ.comp K.subtype)) :
    pr.iterateColimitEquiv hsurj hker hK hdec hLK ha haN hL hexp hcon c hT
      (Module.End.IterateColimit.of T v) = pr.invariantsComap K v := by
  rw [iterateColimitEquiv, Module.End.IterateColimit.equivOfBijective_of]

/-- The equivalence `Representation.IntertwiningMap.iterateColimitEquiv` sends the class of `v` in
the `n`-th stage to the element `w` with `c ^ n • (J a ^ n) w = pr v`. -/
@[simp]
theorem pow_smul_pow_apply_iterateColimitEquiv_mk (n : ℕ) (v : invariants (ρ.comp K.subtype)) :
    c ^ n • (J a ^ n) (pr.iterateColimitEquiv hsurj hker hK hdec hLK ha haN hL hexp hcon c hT
      (Module.End.IterateColimit.mk T n v)) = pr v := by
  have h : ((c • J.invariantsNormalizer ha) ^ n)
      (pr.iterateColimitEquiv hsurj hker hK hdec hLK ha haN hL hexp hcon c hT
        (Module.End.IterateColimit.mk T n v)) = pr.invariantsComap K v := by
    rw [iterateColimitEquiv, Module.End.IterateColimit.pow_apply_equivOfBijective_mk]
  rw [smul_pow, LinearMap.smul_apply] at h
  simpa [Units.smul_def] using congrArg Subtype.val h

include hsurj hker hdec hLK ha haN hL hexp hcon hT in
/-- If the unit multiple `T` of `U = e_K ∘ ρ(φ a)` is stable on `V^K`, then `pr` maps the stable
range of `T` bijectively onto the vectors of `W` fixed by `φ⁻¹(K)`, under the hypotheses of
`Representation.IntertwiningMap.iterateColimitEquiv`. -/
theorem invariantsComap_domRestrict_bijective_of_isStable (h : T.IsStable) :
    Function.Bijective ((pr.invariantsComap K).domRestrict (⨅ n, LinearMap.range (T ^ n))) := by
  let e := pr.iterateColimitEquiv hsurj hker hK hdec hLK ha haN hL hexp hcon c hT
  convert (h.iterateColimitEquiv.trans e).bijective using 1
  ext x
  simp [e]

end

end IntertwiningMap

/-! ### Contracting levels -/

section ContractingLevel

variable {N' : Subgroup G}

omit [SeparatelyContinuousMul G] [CompactSpace K] in
variable (ρ) in
/-- Let `K` be a contracting level for `N`, `N'` and `a`. For every vector `v` and all large `k`,
the vector `ρ (φ(a) ^ k) v` is fixed by `K ∩ N'`. -/
theorem eventually_forall_apply_pow_apply_eq_of_isContractingLevel
    (hl : K.IsContractingLevel N N' φ a) (v : V) :
    ∀ᶠ k : ℕ in atTop, ∀ n' ∈ K ⊓ N', ρ n' (ρ (φ a ^ k) v) = ρ (φ a ^ k) v := by
  filter_upwards [hl.eventually_forall_inv_pow_conj_mem
    ((IsSmooth.isOpen_stabilizer (ρ := ρ) v).mem_nhds (one_mem _))] with k hk n' hn'
  calc ρ n' (ρ (φ a ^ k) v) = ρ (φ a ^ k) (ρ ((φ a ^ k)⁻¹ * n' * φ a ^ k) v) := by
        simp only [map_mul, mul_apply_eq_comp, self_inv_apply]
    _ = ρ (φ a ^ k) v := congrArg _ (mem_stabilizer.1 (hk n' hn'))

variable (ρ) in
/-- Let `K` be a contracting level for `N`, `N'` and `a`, and let conjugation by `a⁻¹` preserve
`φ⁻¹(K)`. The powers of `U = e_K ∘ ρ(φ a)` on `V^K` are the operators of the powers of `φ a`. -/
theorem invariantsUOperator_pow_of_isContractingLevel (hK : TauCeti.HasUnitProOrder A K)
    (hl : K.IsContractingLevel N N' φ a) (ha : ∀ m ∈ K.comap φ, a⁻¹ * m * a ∈ K.comap φ) (k : ℕ) :
    ρ.invariantsUOperator K hK (φ a) ^ k = ρ.invariantsUOperator K hK (φ a ^ k) :=
  ρ.invariantsUOperator_pow K hK (Subgroup.exists_eq_mul_forall_inv_pow_conj_mem
    (L := (K ⊓ N' : Subgroup G)) hl.exists_eq_mul (fun _ h ↦ (Subgroup.mem_inf.1 h).1) ha
    hl.conj_mem hl.inv_conj_mem) k

variable (ρ) in
/-- Let `K` be a contracting level for `N`, `N'` and `a`, and let `a` normalize `φ⁻¹(K)`. For every
vector `v` and all large `k`, the average of `ρ (φ(a) ^ k) v` over `K` lies in the range of any
given power of `U = e_K ∘ ρ(φ a)` on `V^K`. -/
theorem eventually_exists_invariantsUOperator_pow_apply_eq_of_isContractingLevel
    (hK : TauCeti.HasUnitProOrder A K) (hl : K.IsContractingLevel N N' φ a)
    (ha : a ∈ Subgroup.normalizer (K.comap φ : Set M)) (j : ℕ) (v : V) :
    ∀ᶠ k : ℕ in atTop, ∃ y : invariants (ρ.comp K.subtype),
      ((ρ.invariantsUOperator K hK (φ a) ^ j) y : V) = ρ.uOperator K hK (φ a ^ k) v := by
  obtain ⟨i, hi⟩ := eventually_atTop.1
    (ρ.eventually_forall_apply_pow_apply_eq_of_isContractingLevel hl v)
  filter_upwards [eventually_ge_atTop (j + i)] with k hk
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  -- `ρ (φ(a) ^ j)` does not see the average of `ρ (φ(a) ^ (i + r)) v` over `K`.
  have hfac : ∀ c ∈ K, ∃ x y : G, c = x * y ∧ φ a ^ j * x * (φ a ^ j)⁻¹ ∈ K ∧
      ρ y (ρ (φ a ^ (i + r)) v) = ρ (φ a ^ (i + r)) v := fun c hc ↦ by
    obtain ⟨n, hn, m, hm, n', hn', h⟩ := hl.exists_eq_mul c hc
    exact ⟨n * φ m, n', h, hl.pow_conj_mul_mem
      (fun m hm ↦ (Subgroup.mem_normalizer_iff.1 ha m).1 hm) j hn hm,
      hi _ (Nat.le_add_right i r) n' hn'⟩
  refine ⟨⟨_, ρ.uOperator_apply_mem_invariants K hK (φ a ^ (i + r)) v⟩, ?_⟩
  calc ((ρ.invariantsUOperator K hK (φ a) ^ j) ⟨_, _⟩ : V)
      = ρ.uOperator K hK (φ a ^ j) (ρ.uOperator K hK (φ a ^ (i + r)) v) := by
        rw [ρ.invariantsUOperator_pow_of_isContractingLevel hK hl fun m hm ↦
          (Subgroup.mem_normalizer_iff''.1 ha m).1 hm, coe_invariantsUOperator_apply]
    _ = smoothAverage (ρ.comp K.subtype) hK (ρ (φ a ^ j) (ρ (φ a ^ (i + r)) v)) := by
        rw [uOperator_apply, uOperator_apply]
        exact map_apply_smoothAverage_of_factor ρ K hK (smoothAverage (ρ.comp K.subtype) hK)
          (fun c hc w ↦ smoothAverage_apply_apply (ρ.comp K.subtype) hK ⟨c, hc⟩ w) hfac
    _ = ρ.uOperator K hK (φ a ^ (j + i + r)) v := by
        rw [uOperator_apply, add_assoc, pow_add (φ a) j, map_mul, mul_apply_eq_comp]

/-- Let `K` be a contracting level for `N`, `N'` and `a`, let conjugation by `a⁻¹` preserve
`φ⁻¹(K)`, and let `pr` kill the vectors `n v - v` with `n ∈ N`. Then `pr` intertwines the powers of
`U = e_K ∘ ρ(φ a)` on `V^K` with the powers of `a`. -/
theorem IntertwiningMap.map_invariantsUOperator_pow_apply_of_isContractingLevel
    (pr : IntertwiningMap (ρ.comp φ) J)
    (hN : Coinvariants.ker (ρ.comp N.subtype) ≤ LinearMap.ker pr.toLinearMap)
    (hK : TauCeti.HasUnitProOrder A K) (hl : K.IsContractingLevel N N' φ a)
    (ha : ∀ m ∈ K.comap φ, a⁻¹ * m * a ∈ K.comap φ) (k : ℕ) (x : invariants (ρ.comp K.subtype)) :
    pr ((ρ.invariantsUOperator K hK (φ a) ^ k) x : V) = J (a ^ k) (pr x) :=
  pr.map_invariantsUOperator_pow_apply (L := (K ⊓ N' : Subgroup G)) hN hK
    (fun c hc ↦ (hl.exists_eq_mul c hc).imp fun _ ↦ And.imp_left fun hn ↦ (Subgroup.mem_inf.1 hn).2)
    ha (fun n' hn' ↦ (Subgroup.mem_inf.1 (hl.inv_conj_mem n' hn')).1) k x

/-- Let `K` be a contracting level for `N`, `N'` and `a`, let `pr` kill the vectors `n v - v` with
`n ∈ N`, and let `f` be a linear map on `W` that is invariant under `φ⁻¹(K)`. For large `k`,
averaging `ρ(φ(a) ^ k) v` over `K` does not change the value of `f ∘ pr`. -/
theorem IntertwiningMap.eventually_apply_uOperator_pow_apply_eq_of_isContractingLevel
    {X : Type*} [AddCommGroup X] [Module A X] (pr : IntertwiningMap (ρ.comp φ) J)
    (hN : Coinvariants.ker (ρ.comp N.subtype) ≤ LinearMap.ker pr.toLinearMap)
    (hK : TauCeti.HasUnitProOrder A K) (hl : K.IsContractingLevel N N' φ a) {f : W →ₗ[A] X}
    (hf : ∀ m ∈ K.comap φ, ∀ w, f (J m w) = f w) (v : V) :
    ∀ᶠ k : ℕ in atTop, f (pr (ρ.uOperator K hK (φ a ^ k) v)) = f (J (a ^ k) (pr v)) := by
  filter_upwards [ρ.eventually_forall_apply_pow_apply_eq_of_isContractingLevel hl v] with k hk
  have hpr (m : M) (x : V) : pr (ρ (φ m) x) = J m (pr x) := pr.isIntertwining _ _ m x
  have h := ρ.map_smoothAverage_apply_of_exists_eq_mul (L := (K ⊓ N' : Subgroup G)) hK
    (fun c hc ↦ (hl.exists_eq_mul c hc).imp fun _ ↦ And.imp_left fun hn ↦ (Subgroup.mem_inf.1 hn).2)
    (f ∘ₗ pr.toLinearMap) (hN.trans (LinearMap.ker_le_ker_comp _ _))
    (fun m hm ↦ by simp only [LinearMap.comp_apply, toLinearMap_apply, hpr, hf m hm]) hk
  simpa only [LinearMap.comp_apply, toLinearMap_apply, uOperator_apply, ← map_pow φ, hpr] using h

end ContractingLevel

/-! ### The Jacquet module of a subgroup `P` with normal subgroup `N` -/

section Jacquet

open Pointwise in
private theorem isUnit_relIndex_conjAct_smul (hK : TauCeti.HasUnitProOrder A K)
    (hKo : IsOpen (K : Set G)) (g : G) : IsUnit ((ConjAct.toConjAct g • K).relIndex K : A) :=
  hK.isUnit_index (K.isOpen_conjAct_smul_subgroupOf hKo g)

variable (ρ) in
private theorem invariantsDoubleCosetOperator_eq_unit_smul (hK : TauCeti.HasUnitProOrder A K)
    (hKo : IsOpen (K : Set G)) (g : G) : ρ.invariantsDoubleCosetOperator K g =
      (isUnit_relIndex_conjAct_smul hK hKo g).unit • ρ.invariantsUOperator K hK g := by
  simpa [Units.smul_def] using ρ.invariantsDoubleCosetOperator_eq_relIndex_smul_invariantsUOperator
    K hK (K.isOpen_conjAct_smul_subgroupOf hKo g)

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
    hLK ha haN hL hexp hcon (isUnit_relIndex_conjAct_smul hK hKo (φ a : G)).unit
    (invariantsDoubleCosetOperator_eq_unit_smul ρ hK hKo (φ a : G))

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
    (isUnit_relIndex_conjAct_smul hK hKo (φ a : G)).unit
    (invariantsDoubleCosetOperator_eq_unit_smul ρ hK hKo (φ a : G)) n v
  rw [Units.smul_def, Units.val_pow_eq_pow_val, IsUnit.unit_spec, jacquetMk_apply] at h
  rw [doubleCosetIterateColimitEquiv]
  exact h

include hK hKo hdec hLK ha haN hL hexp hcon in
/-- If `[K a K]` is stable on `V^K`, the projection onto the Jacquet module maps its stable range
bijectively onto `(V_N)^{K_M}`, under the hypotheses of
`Representation.doubleCosetIterateColimitEquiv`. -/
theorem jacquetMk_invariantsComap_domRestrict_bijective_of_isStable
    (h : (ρ.invariantsDoubleCosetOperator K (φ a : G)).IsStable) :
    Function.Bijective (((ρ.jacquetMk N φ).invariantsComap K).domRestrict
      (⨅ n, LinearMap.range (ρ.invariantsDoubleCosetOperator K (φ a : G) ^ n))) :=
  (ρ.jacquetMk N φ).invariantsComap_domRestrict_bijective_of_isStable
    (ρ.jacquetMk_surjective N φ) (ρ.ker_jacquetMk N φ) hK hdec hLK ha haN hL hexp hcon
    (isUnit_relIndex_conjAct_smul hK hKo (φ a : G)).unit
    (invariantsDoubleCosetOperator_eq_unit_smul ρ hK hKo (φ a : G)) h

end Jacquet

end Representation
