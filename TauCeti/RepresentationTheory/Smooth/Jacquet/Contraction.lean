/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.End.Stable
public import TauCeti.RepresentationTheory.Smooth.UOperator.Basic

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

So the direct limit of `V^K` along `U`, or along a unit multiple of `U` such as the double coset
operator `[K φ(a) K]`, is `(V_N)^{K_M}`. When the operator is stable, `pr` maps its stable range
bijectively onto `(V_N)^{K_M}`. The map `V^K → (V_N)^{K_M}` itself need not be injective or
surjective.

The first results are stated for any surjective intertwining map `pr` with kernel `V(N)`, so that
they apply to every model of the Jacquet module.

## Main definitions

* `Representation.IntertwiningMap.invariantsComap`: the map from the `K`-invariants to the
  invariants of the preimage of `K`.
* `Representation.IntertwiningMap.iterateColimitEquiv`: the direct limit of `V^K` along a unit
  multiple of `U` is `(V_N)^{K_M}`.
* `Representation.jacquetMk`: the projection of a representation onto the coinvariants of a normal
  subgroup of a subgroup `P`, as an intertwining map for a homomorphism `M → P`.
* `Representation.doubleCosetIterateColimitEquiv`: the direct limit of `V^K` along `[K φ(a) K]` is
  `(V_N)^{K_M}`.

## Main results

* `Representation.IntertwiningMap.map_uOperator_apply`: `pr (U v) = a (pr v)` on `V^K`.
* `Representation.IntertwiningMap.apply_eq_zero_iff_exists_invariantsUOperator_pow_apply_eq_zero`:
  the kernel of `pr` on `V^K`.
* `Representation.IntertwiningMap.exists_apply_eq_apply_pow_apply`: the image of `V^K` under `pr`.
* `Representation.bijective_jacquetMk_domRestrict_of_isStable`: for a stable double coset operator,
  `pr` maps the stable range bijectively onto `(V_N)^{K_M}`.

## References

* J. Bernstein, *Second adjointness for representations of reductive `p`-adic groups* (1987),
  §5.1–5.3.
* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §4.1.
* J.-F. Dat, D. Helm, R. Kurinczuk and G. Moss, *Finiteness for Hecke algebras of `p`-adic groups*,
  §4.
-/

public section

open Filter Topology

namespace Representation

variable {A G M V W : Type*} [CommRing A] [Group G] [Group M] [AddCommGroup V] [Module A V]
  [AddCommGroup W] [Module A W] {ρ : Representation A G V} {φ : M →* G} {J : Representation A M W}

namespace IntertwiningMap

/-- An intertwining map from the restriction of `ρ` along `φ : M → G` to `J` maps the vectors
fixed by a subgroup `K` of `G` to vectors fixed by its preimage under `φ`. -/
noncomputable def invariantsComap (pr : IntertwiningMap (ρ.comp φ) J) (K : Subgroup G) :
    invariants (ρ.comp K.subtype) →ₗ[A] invariants (J.comp (K.comap φ).subtype) :=
  pr.toLinearMap.restrict fun v hv m ↦ by
    have h : ρ (φ m) v = v := hv ⟨φ m, m.property⟩
    have h' : pr (ρ (φ m) v) = J m (pr v) := IntertwiningMap.isIntertwining _ _ pr (m : M) v
    rw [h] at h'
    exact h'.symm

/-- The underlying value of `Representation.IntertwiningMap.invariantsComap`. -/
@[simp]
theorem coe_invariantsComap_apply (pr : IntertwiningMap (ρ.comp φ) J) (K : Subgroup G)
    (v : invariants (ρ.comp K.subtype)) : (pr.invariantsComap K v : W) = pr v :=
  (rfl)

end IntertwiningMap

variable [TopologicalSpace G] [SeparatelyContinuousMul G] [IsSmooth ρ]
  {N K : Subgroup G} [CompactSpace K] {L : Set G} {a : M}

/-- Let conjugation by `t ^ k` carry each element of `N` into `K` for all large `k`. Then every
vector in the span of the vectors `n v - v` with `n ∈ N` is killed by `e_K ∘ ρ(t ^ k)` for all
large `k`. -/
theorem eventually_uOperator_pow_apply_eq_zero_of_mem_coinvariantsKer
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
  refine map_smoothAverage_of_forall_apply_eq (ρ.comp K.subtype) hK pr.toLinearMap fun c ↦ ?_
  obtain ⟨n, hn, m, hm, l, hl, hc⟩ := hdec c c.property
  have hfac : (c : G) * φ a = n * (φ (a * (a⁻¹ * m * a)) * ((φ a)⁻¹ * l * φ a)) := by
    rw [hc]; simp [mul_assoc]
  have hker : pr (ρ n (ρ (φ (a * (a⁻¹ * m * a))) v)) = pr (ρ (φ (a * (a⁻¹ * m * a))) v) := by
    rw [← sub_eq_zero, ← map_sub]
    exact hN (Submodule.subset_span ⟨(⟨n, hn⟩, _), rfl⟩)
  calc pr (ρ c (ρ (φ a) v)) = pr (ρ n (ρ (φ (a * (a⁻¹ * m * a))) v)) := by
        rw [← mul_apply_eq_comp, ← map_mul, hfac, map_mul, map_mul, mul_apply_eq_comp,
          mul_apply_eq_comp, hL l hl]
    _ = J a (J (a⁻¹ * m * a) (pr v)) := by rw [hker, hpr, map_mul, mul_apply_eq_comp]
    _ = pr (ρ (φ a) v) := by rw [hpr]; exact congrArg (J a) (hv ⟨_, ha m hm⟩)

/-- Let `K` factor as `N φ(φ⁻¹(K)) L`, let `a⁻¹` conjugate `φ⁻¹(K)` into itself, let `φ(a)⁻¹`
conjugate `L` into `K`, and let `pr` kill the vectors `n v - v` with `n ∈ N`. Then `pr` intertwines
the operator `U = e_K ∘ ρ(φ a)` on `V^K` with `J a`. -/
theorem map_uOperator_apply
    (hN : Coinvariants.ker (ρ.comp N.subtype) ≤ LinearMap.ker pr.toLinearMap)
    (hK : TauCeti.HasUnitProOrder A K)
    (hdec : ∀ c ∈ K, ∃ n ∈ N, ∃ m ∈ K.comap φ, ∃ l ∈ L, c = n * φ m * l)
    (ha : ∀ m ∈ K.comap φ, a⁻¹ * m * a ∈ K.comap φ)
    (hL : ∀ l ∈ L, (φ a)⁻¹ * l * φ a ∈ K) {v : V} (hv : v ∈ invariants (ρ.comp K.subtype)) :
    pr (ρ.uOperator K hK (φ a) v) = J a (pr v) :=
  pr.map_uOperator_apply_of_forall_apply_eq hN hK hdec ha
    (pr.invariantsComap K ⟨v, hv⟩).property fun l hl ↦ hv ⟨_, hL l hl⟩

end IntertwiningMap

omit [TopologicalSpace G] [SeparatelyContinuousMul G] in
private theorem pow_mul_mul_inv_mem {s : Set G} {t : G} (h : ∀ x ∈ s, t * x * t⁻¹ ∈ s) (k : ℕ) :
    ∀ x ∈ s, t ^ k * x * (t ^ k)⁻¹ ∈ s := by
  induction k with
  | zero => simp
  | succ k ih =>
    intro x hx
    simpa [pow_succ', mul_assoc] using h _ (ih x hx)

omit [TopologicalSpace G] [SeparatelyContinuousMul G] in
private theorem inv_pow_mul_mul_mem {s : Set G} {t : G} (h : ∀ x ∈ s, t⁻¹ * x * t ∈ s) (k : ℕ) :
    ∀ x ∈ s, (t ^ k)⁻¹ * x * t ^ k ∈ s := by
  simpa using pow_mul_mul_inv_mem (t := t⁻¹) (by simpa using h) k

namespace IntertwiningMap

variable (pr : IntertwiningMap (ρ.comp φ) J)

omit [IsSmooth ρ] [TopologicalSpace G] [SeparatelyContinuousMul G] [CompactSpace K] in
private theorem exists_factor
    (hdec : ∀ c ∈ K, ∃ n ∈ K ⊓ N, ∃ m ∈ K.comap φ, ∃ l ∈ L, c = n * φ m * l) (hLK : L ⊆ K)
    (ha : ∀ m ∈ K.comap φ, a⁻¹ * m * a ∈ K.comap φ)
    (haN : ∀ n ∈ K ⊓ N, φ a * n * (φ a)⁻¹ ∈ K ⊓ N) (hL : ∀ l ∈ L, (φ a)⁻¹ * l * φ a ∈ L) :
    ∀ c ∈ K, ∃ x y : G, c = x * y ∧ φ a * x * (φ a)⁻¹ ∈ K ∧
      ∀ k : ℕ, (φ a ^ k)⁻¹ * y * φ a ^ k ∈ K := by
  intro c hc
  obtain ⟨n, hn, m, hm, l, hl, rfl⟩ := hdec c hc
  refine ⟨n, φ m * l, mul_assoc _ _ _, (Subgroup.mem_inf.1 (haN n hn)).left, fun k ↦ ?_⟩
  have h₁ : φ ((a ^ k)⁻¹ * m * a ^ k) ∈ K :=
    inv_pow_mul_mul_mem (s := (K.comap φ : Set M)) ha k m hm
  have h₂ := hLK (inv_pow_mul_mul_mem hL k l hl)
  simpa [mul_assoc] using K.mul_mem h₁ h₂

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
  have hpow := ρ.invariantsUOperator_pow K hK (exists_factor hdec hLK ha haN hL)
  constructor
  · intro hv
    have hv' : (v : V) ∈ Coinvariants.ker (ρ.comp N.subtype) := hker ▸ hv
    have hev : ∀ n ∈ N, ∀ᶠ k : ℕ in atTop, φ a ^ k * n * (φ a ^ k)⁻¹ ∈ K := fun n hn ↦ by
      obtain ⟨j, hj⟩ := hexp n hn
      filter_upwards [eventually_ge_atTop j] with k hk
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hk
      have h : φ a ^ i * (φ a ^ j * n * (φ a ^ j)⁻¹) * (φ a ^ i)⁻¹ ∈ K ⊓ N :=
        pow_mul_mul_inv_mem (s := ((K ⊓ N : Subgroup G) : Set G)) haN i _ hj
      simpa [pow_add, mul_assoc] using (Subgroup.mem_inf.1 h).left
    obtain ⟨k, hk⟩ :=
      (eventually_uOperator_pow_apply_eq_zero_of_mem_coinvariantsKer hK hev hv').exists
    exact ⟨k, Subtype.ext (by rw [hpow, coe_invariantsUOperator_apply, hk, ZeroMemClass.coe_zero])⟩
  · rintro ⟨k, hk⟩
    have h := pr.map_uOperator_apply (a := a ^ k) hker.ge hK
      (fun c hc ↦
        let ⟨n, hn, h⟩ := hdec c hc
        ⟨n, (Subgroup.mem_inf.1 hn).right, h⟩)
      (inv_pow_mul_mul_mem (s := (K.comap φ : Set M)) ha k)
      (by simpa using fun l hl ↦ hLK (inv_pow_mul_mul_mem hL k l hl)) v.property
    rw [map_pow, ← coe_invariantsUOperator_apply, ← hpow, hk, ZeroMemClass.coe_zero, map_zero] at h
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
      (inv_pow_mul_mul_mem (s := (K.comap φ : Set M)) ha k) hw fun l hl ↦ ?_⟩
  rw [map_pow]
  exact hk l hl

/-! ### The colimit along the operator -/

omit [IsSmooth ρ] [TopologicalSpace G] [SeparatelyContinuousMul G] [CompactSpace K] in
/-- An element normalizing `H` acts on the `H`-invariants. -/
private noncomputable def invariantsNormalizer {H : Subgroup M}
    (ha : a ∈ Subgroup.normalizer (H : Set M)) : Module.End A (invariants (J.comp H.subtype)) :=
  (J a).restrict fun _ hw ↦ apply_mem_invariants_of_mem_normalizer ha hw

private theorem coe_invariantsNormalizer_apply {H : Subgroup M}
    (ha : a ∈ Subgroup.normalizer (H : Set M)) (w : invariants (J.comp H.subtype)) :
    (invariantsNormalizer ha w : W) = J a w :=
  (rfl)

private theorem coe_invariantsNormalizer_pow_apply {H : Subgroup M}
    (ha : a ∈ Subgroup.normalizer (H : Set M)) (k : ℕ) (w : invariants (J.comp H.subtype)) :
    ((invariantsNormalizer ha ^ k) w : W) = J (a ^ k) w := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, coe_invariantsNormalizer_apply, ih, pow_succ', map_mul,
      mul_apply_eq_comp]

private theorem bijective_invariantsNormalizer {H : Subgroup M}
    (ha : a ∈ Subgroup.normalizer (H : Set M)) :
    Function.Bijective (invariantsNormalizer (J := J) ha) := by
  refine ⟨fun x y h ↦ Subtype.ext ((J.apply_bijective a).1 (congrArg Subtype.val h)), fun w ↦ ?_⟩
  refine ⟨invariantsNormalizer (inv_mem ha) w, Subtype.ext ?_⟩
  rw [coe_invariantsNormalizer_apply, coe_invariantsNormalizer_apply, ← mul_apply_eq_comp,
    ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]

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
    let ⟨n, hn, h⟩ := hdec c hc
    ⟨n, (Subgroup.mem_inf.1 hn).right, h⟩
  Module.End.IterateColimit.equivOfBijective (S := c • invariantsNormalizer ha)
    (pr.invariantsComap K)
    (by
      ext v
      simp [hT, coe_invariantsNormalizer_apply, Units.smul_def,
        pr.map_uOperator_apply hker.ge hK hdec' ha' (fun l hl ↦ hLK (hL l hl)) v.property])
    ((MulAction.bijective c).comp (bijective_invariantsNormalizer ha))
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
      simp [Units.smul_def, coe_invariantsNormalizer_pow_apply, h])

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
theorem smul_apply_iterateColimitEquiv_mk (n : ℕ) (v : invariants (ρ.comp K.subtype)) :
    c ^ n • (J a ^ n) (pr.iterateColimitEquiv hsurj hker hK hdec hLK ha haN hL hexp hcon c hT
      (Module.End.IterateColimit.mk T n v)) = pr v := by
  have h : ((c • invariantsNormalizer ha) ^ n)
      (pr.iterateColimitEquiv hsurj hker hK hdec hLK ha haN hL hexp hcon c hT
        (Module.End.IterateColimit.mk T n v)) = pr.invariantsComap K v := by
    rw [iterateColimitEquiv, Module.End.IterateColimit.pow_apply_equivOfBijective_mk]
  rw [smul_pow, LinearMap.smul_apply] at h
  simpa [Units.smul_def, coe_invariantsNormalizer_pow_apply] using congrArg Subtype.val h

include hsurj hker hdec hLK ha haN hL hexp hcon hT in
/-- If the unit multiple `T` of `U = e_K ∘ ρ(φ a)` is stable on `V^K`, then `pr` maps the stable
range of `T` bijectively onto the vectors of `W` fixed by `φ⁻¹(K)`, under the hypotheses of
`Representation.IntertwiningMap.iterateColimitEquiv`. -/
theorem bijective_invariantsComap_domRestrict_of_isStable (h : T.IsStable) :
    Function.Bijective ((pr.invariantsComap K).domRestrict (⨅ n, LinearMap.range (T ^ n))) := by
  let e := pr.iterateColimitEquiv hsurj hker hK hdec hLK ha haN hL hexp hcon c hT
  convert (h.iterateColimitEquiv.trans e).bijective using 1
  ext x
  simp [e]

end

end IntertwiningMap

/-! ### The Jacquet module of a subgroup `P` with normal subgroup `N` -/

section Jacquet

open Pointwise in
private theorem isUnit_relIndex_conjAct_smul (hK : TauCeti.HasUnitProOrder A K)
    (hKo : IsOpen (K : Set G)) (g : G) : IsUnit ((ConjAct.toConjAct g • K).relIndex K : A) :=
  hK.isUnit_index (K.isOpen_conjAct_smul_subgroupOf hKo g)

variable {P : Subgroup G} (N : Subgroup P) [N.Normal] (φ : M →* P) (ρ)

omit [TopologicalSpace G] [SeparatelyContinuousMul G] [IsSmooth ρ] in
/-- The projection `V → V_N` onto the coinvariants of a normal subgroup `N` of `P ≤ G`, as an
intertwining map of representations of `M` along `φ : M → P`. For a parabolic subgroup `P` with
unipotent radical `N` and Levi factor `M`, this is the projection onto the unnormalized Jacquet
module. -/
noncomputable def jacquetMk : IntertwiningMap (ρ.comp (P.subtype.comp φ))
    ((toCoinvariants (ρ.comp P.subtype) N).comp φ) where
  toLinearMap := Coinvariants.mk ((ρ.comp P.subtype).comp N.subtype)
  isIntertwining' _ := by
    ext
    simp

omit [TopologicalSpace G] [SeparatelyContinuousMul G] [IsSmooth ρ] in
/-- The projection onto the Jacquet module sends a vector to its class. -/
@[simp]
theorem jacquetMk_apply (v : V) :
    ρ.jacquetMk N φ v = Coinvariants.mk ((ρ.comp P.subtype).comp N.subtype) v :=
  (rfl)

omit [TopologicalSpace G] [SeparatelyContinuousMul G] [IsSmooth ρ] in
/-- The projection onto the Jacquet module is surjective. -/
theorem jacquetMk_surjective : Function.Surjective (ρ.jacquetMk N φ) := fun x ↦ by
  obtain ⟨v, hv⟩ := Coinvariants.mk_surjective _ x
  exact ⟨v, (ρ.jacquetMk_apply N φ v).trans hv⟩

omit [TopologicalSpace G] [SeparatelyContinuousMul G] [IsSmooth ρ] in
/-- The kernel of the projection onto the Jacquet module is the span of the vectors `n v - v` with
`n` in `N`, regarded as a subgroup of `G`. -/
theorem ker_jacquetMk : LinearMap.ker (ρ.jacquetMk N φ).toLinearMap =
    Coinvariants.ker (ρ.comp (N.map P.subtype).subtype) := by
  have h : (ρ.comp P.subtype).comp N.subtype =
      (ρ.comp (N.map P.subtype).subtype).comp (P.subtype.subgroupMap N) := by
    ext
    simp
  rw [← coinvariantsKer_comp_of_surjective _ _ (P.subtype.subgroupMap_surjective N), ← h]
  exact Submodule.ker_mkQ _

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
  (ρ.jacquetMk N φ).iterateColimitEquiv (ρ.jacquetMk_surjective N φ) (ρ.ker_jacquetMk N φ) hK
    (by simpa using hdec) hLK ha (by simpa using haN) (by simpa using hL) (by simpa using hexp)
    (by simpa using hcon)
    (isUnit_relIndex_conjAct_smul hK hKo (φ a : G)).unit
    (by simpa [Units.smul_def] using
        ρ.invariantsDoubleCosetOperator_eq_relIndex_smul_invariantsUOperator K hK
          (K.isOpen_conjAct_smul_subgroupOf hKo (φ a : G)))

/-- Along the canonical map from `V^K`, the equivalence
`Representation.doubleCosetIterateColimitEquiv` is the projection onto the Jacquet module. -/
@[simp]
theorem doubleCosetIterateColimitEquiv_of (v : invariants (ρ.comp K.subtype)) :
    ρ.doubleCosetIterateColimitEquiv N φ hK hKo hdec hLK ha haN hL hexp hcon
      (Module.End.IterateColimit.of _ v) = (ρ.jacquetMk N φ).invariantsComap K v := by
  rw [doubleCosetIterateColimitEquiv, IntertwiningMap.iterateColimitEquiv_of]

include hK hKo hdec hLK ha haN hL hexp hcon in
/-- If `[K a K]` is stable on `V^K`, the projection onto the Jacquet module maps its stable range
bijectively onto `(V_N)^{K_M}`, under the hypotheses of
`Representation.doubleCosetIterateColimitEquiv`. -/
theorem bijective_jacquetMk_domRestrict_of_isStable
    (h : (ρ.invariantsDoubleCosetOperator K (φ a : G)).IsStable) :
    Function.Bijective (((ρ.jacquetMk N φ).invariantsComap K).domRestrict
      (⨅ n, LinearMap.range (ρ.invariantsDoubleCosetOperator K (φ a : G) ^ n))) := by
  let e := ρ.doubleCosetIterateColimitEquiv N φ hK hKo hdec hLK ha haN hL hexp hcon
  convert (h.iterateColimitEquiv.trans e).bijective using 1
  ext x
  simp [e]

end Jacquet

end Representation
