/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.PerfectClosure
public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.Algebra.CharP.Frobenius.PowRingHom
public import TauCeti.Algebra.Colimit.Ring.Iterate
public import TauCeti.RingTheory.Perfect.IsPRadical.Basic

/-!
# The colimit perfection of a ring in which `p` vanishes

Let `p` be a prime and `A` a commutative ring with `p = 0`. The *colimit perfection* of `A` is the
direct limit `A → A → A → ⋯` along the `p`-th power map `x ↦ x ^ p`, that is the iterate colimit
`RingHom.IterateColimit (TauCeti.powRingHom A p hA)`, whose general API it specializes. Writing
`mk n x` for the class of `x` in the `n`-th copy, it is the element `x ^ (1 / p ^ n)`: its
`p ^ n`-th power is `of x = mk 0 x`. The map `of : A → ColimitPerfection A p hA` is `p`-radical,
its target is perfect, and every ring map from `A` to a perfect ring extends uniquely along it.

This is the construction of Mathlib's `PerfectClosure A p`, to which it is isomorphic when `A` has
characteristic `p` (`TauCeti.ColimitPerfection.ringEquivPerfectClosure`). Mathlib's version needs
`CharP A p`, which the zero ring does not satisfy. The colimit perfection only asks that `p`
vanish, so it is defined on every ring of sections of a scheme over `𝔽_p`, including the zero ring
of sections over the empty open. It commutes with localization
(`TauCeti.ColimitPerfection.isLocalization_away`): this is what makes
`U ↦ ColimitPerfection Γ(X, U)` glue, over the affine opens `U` of a scheme `X` over `𝔽_p`, to the
perfection of `X`.

## Main definitions

* `TauCeti.ColimitPerfection A p hA`: the colimit perfection of `A`, for `hA : (p : A) = 0`.
* `TauCeti.ColimitPerfection.mk A p hA n`: the inclusion of the `n`-th copy of `A`, so that
  `mk A p hA n x` is the `p ^ n`-th root of `of A p hA x`.
* `TauCeti.ColimitPerfection.of A p hA`: the canonical map `A →+* ColimitPerfection A p hA`.
* `TauCeti.ColimitPerfection.lift`: the universal property, the equivalence between ring maps from
  `A` and from its colimit perfection to a perfect ring.
* `TauCeti.ColimitPerfection.equivOfIsPRadical`: the isomorphism from the colimit perfection of `A`
  to any perfect ring that receives a `p`-radical map from `A`.
* `TauCeti.ColimitPerfection.map`: functoriality in ring maps.
* `TauCeti.ColimitPerfection.ringEquivPerfectClosure`: the comparison with Mathlib's
  `PerfectClosure A p` for rings of characteristic `p`.

## Main results

* `TauCeti.ColimitPerfection.mk_eq_mk_iff`: `mk n x = mk n y` iff `x ^ p ^ k = y ^ p ^ k` for some
  `k`.
* `TauCeti.ColimitPerfection.perfectRing`: the colimit perfection is a perfect ring.
* `TauCeti.ColimitPerfection.isPRadical`: the map `of` is `p`-radical.
* `TauCeti.ColimitPerfection.of_bijective`: a perfect ring is its own colimit perfection.
* `TauCeti.ColimitPerfection.map_surjective`: colimit perfection preserves surjectivity by
  `RingHom.IterateColimit.map_surjective`.
* `TauCeti.ColimitPerfection.isLocalization_away`: the colimit perfection of the localization
  `A[1 / f]` is the localization of the colimit perfection of `A` away from `of f`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Definition 3.1 and Lemma 3.4.
-/

public noncomputable section

namespace TauCeti

variable (A : Type*) [CommRing A] (p : ℕ) [hp : Fact p.Prime] (hA : (p : A) = 0)

/-- The *colimit perfection* of a ring `A` in which the prime `p` vanishes: the direct limit of
`A → A → A → ⋯` along the `p`-th power map, the iterate colimit of `TauCeti.powRingHom A p hA`.
Unlike Mathlib's `PerfectClosure A p`, it does not require `CharP A p`, and so it is defined for
the zero ring. It is an abbreviation so that it inherits the ring structure of the direct limit. -/
abbrev ColimitPerfection : Type _ :=
  (powRingHom A p hA).IterateColimit

namespace ColimitPerfection

/-- The inclusion of the `n`-th copy of `A` in its colimit perfection: `mk A p hA n x` is the
`p ^ n`-th root of `of A p hA x`. -/
def mk (n : ℕ) : A →+* ColimitPerfection A p hA :=
  RingHom.IterateColimit.mk (powRingHom A p hA) n

/-- The canonical map from `A` to its colimit perfection. -/
def of : A →+* ColimitPerfection A p hA :=
  mk A p hA 0

@[simp]
theorem mk_zero_eq_of : mk A p hA 0 = of A p hA :=
  (rfl)

/-- `mk A p hA n` is the map from the `n`-th stage of the iterate colimit of `powRingHom A p hA`. -/
theorem mk_eq_iterateColimit_mk (n : ℕ) :
    mk A p hA n = RingHom.IterateColimit.mk (powRingHom A p hA) n :=
  (rfl)

/-- `of A p hA` is the canonical map to the iterate colimit of `powRingHom A p hA`. -/
theorem of_eq_iterateColimit_of : of A p hA = RingHom.IterateColimit.of (powRingHom A p hA) :=
  RingHom.IterateColimit.mk_zero _

variable {A p hA}

/-- Every element of the colimit perfection is the image of some `x` in some copy of `A`. -/
theorem exists_eq_mk (z : ColimitPerfection A p hA) : ∃ (n : ℕ) (x : A), z = mk A p hA n x :=
  RingHom.IterateColimit.exists_eq_mk z

/-- Two elements of the colimit perfection come from the same copy of `A`. -/
theorem exists_eq_mk₂ (z w : ColimitPerfection A p hA) :
    ∃ (n : ℕ) (x y : A), z = mk A p hA n x ∧ w = mk A p hA n y :=
  RingHom.IterateColimit.exists_eq_mk₂ z w

/-- The class of `x ^ p ^ k` in the `(n + k)`-th copy of `A` is the class of `x` in the `n`-th
copy. -/
@[simp]
theorem mk_add_apply_pow_pow (n k : ℕ) (x : A) :
    mk A p hA (n + k) (x ^ p ^ k) = mk A p hA n x := by
  rw [mk, mk, ← iterate_powRingHom hA, RingHom.IterateColimit.mk_add_iterate]

theorem mk_succ_apply_pow (n : ℕ) (x : A) : mk A p hA (n + 1) (x ^ p) = mk A p hA n x := by
  simpa using mk_add_apply_pow_pow (hA := hA) n 1 x

theorem of_eq_mk (n : ℕ) (x : A) : of A p hA x = mk A p hA n (x ^ p ^ n) := by
  have h := mk_add_apply_pow_pow (hA := hA) 0 n x
  rw [zero_add] at h
  rw [h, mk_zero_eq_of]

/-- The `p ^ n`-th power of `mk n x` is `of x`. -/
@[simp]
theorem mk_pow_pow (n : ℕ) (x : A) : mk A p hA n x ^ p ^ n = of A p hA x := by
  rw [← map_pow, ← of_eq_mk]

/-- The `p`-th power of `mk (n + 1) x` is `mk n x`. -/
@[simp]
theorem mk_succ_pow (n : ℕ) (x : A) : mk A p hA (n + 1) x ^ p = mk A p hA n x := by
  rw [← map_pow, mk_succ_apply_pow]

/-- **Equality in the colimit perfection.** Two elements of the same copy of `A` agree in the
colimit perfection exactly when they agree after raising to some power `p ^ k`. -/
theorem mk_eq_mk_iff {n : ℕ} {x y : A} :
    mk A p hA n x = mk A p hA n y ↔ ∃ k : ℕ, x ^ p ^ k = y ^ p ^ k := by
  simp only [mk, RingHom.IterateColimit.mk_eq_mk_iff, iterate_powRingHom]

theorem mk_eq_zero_iff {n : ℕ} {x : A} : mk A p hA n x = 0 ↔ ∃ k : ℕ, x ^ p ^ k = 0 := by
  simp only [mk, RingHom.IterateColimit.mk_eq_zero_iff, iterate_powRingHom]

theorem of_eq_zero_iff {x : A} : of A p hA x = 0 ↔ ∃ k : ℕ, x ^ p ^ k = 0 :=
  mk_eq_zero_iff

/-- The prime `p` vanishes in the colimit perfection. -/
theorem natCast_eq_zero : (p : ColimitPerfection A p hA) = 0 := by
  rw [← map_natCast (of A p hA), hA, map_zero]

variable (A p hA)

/-- **The colimit perfection is a perfect ring**: the `p`-th root of `mk n x` is `mk (n + 1) x`,
and `p`-th powers are injective because equality is tested after raising to powers of `p`. -/
instance perfectRing : PerfectRing (ColimitPerfection A p hA) p where
  bijective_frobenius := by
    refine ⟨fun z w h ↦ ?_, fun z ↦ ?_⟩
    · obtain ⟨n, x, y, rfl, rfl⟩ := exists_eq_mk₂ z w
      simp only [← map_pow] at h
      obtain ⟨k, hk⟩ := mk_eq_mk_iff.1 h
      exact mk_eq_mk_iff.2 ⟨k + 1, by rw [pow_succ', pow_mul, pow_mul, hk]⟩
    · obtain ⟨n, x, rfl⟩ := exists_eq_mk z
      exact ⟨mk A p hA (n + 1) x, mk_succ_pow n x⟩

/-- **The map from a ring to its colimit perfection is `p`-radical**: a power `p ^ n` of each
element comes from `A`, and the kernel consists of `p`-nilpotent elements. -/
instance isPRadical : IsPRadical (of A p hA) p where
  pow_mem' z := by
    obtain ⟨n, x, rfl⟩ := exists_eq_mk z
    exact ⟨n, x, (mk_pow_pow n x).symm⟩
  ker_le' x hx := by
    obtain ⟨k, hk⟩ := of_eq_zero_iff.1 (RingHom.mem_ker.1 hx)
    exact mem_pNilradical.2 ⟨k, hk⟩

/-- **A perfect ring is its own colimit perfection**: when the `p`-th power map of `A` is
bijective, so is the map from `A` to its colimit perfection. -/
theorem of_bijective [PerfectRing A p] : Function.Bijective (of A p hA) := by
  rw [of, mk, RingHom.IterateColimit.mk_zero, RingHom.IterateColimit.of_bijective_iff,
    show ⇑(powRingHom A p hA) = (· ^ p) from funext (powRingHom_apply hA)]
  exact PerfectRing.bijective_frobenius

/-! ### The universal property -/

variable {A p hA} in
/-- Ring maps from the colimit perfection to a semiring `M` in which `x ↦ x ^ p` is injective (for
instance a perfect ring, or a reduced ring of characteristic `p`) agree once they agree on `A`. -/
theorem hom_ext_of_injective_pow {M : Type*} [Semiring M]
    (hM : Function.Injective fun x : M ↦ x ^ p) {g₁ g₂ : ColimitPerfection A p hA →+* M}
    (h : g₁.comp (of A p hA) = g₂.comp (of A p hA)) : g₁ = g₂ := by
  refine RingHom.ext fun z ↦ ?_
  obtain ⟨n, x, rfl⟩ := exists_eq_mk z
  have hn : Function.Injective fun y : M ↦ y ^ p ^ n := by
    simpa only [pow_iterate] using hM.iterate n
  refine hn ?_
  dsimp only
  rw [← map_pow g₁, ← map_pow g₂, mk_pow_pow]
  exact RingHom.congr_fun h x

section Lift

variable {M : Type*} [CommRing M] [PerfectRing M p]

variable {A p hA}

variable (hA) in
/-- **The universal property of the colimit perfection**: ring maps from the colimit perfection of
`A` to a perfect ring `M` correspond to ring maps `A →+* M`. The forward direction extends a ring
map along the map from `A` to its colimit perfection, and the inverse restricts to `A`. The ring `M`
may be the zero ring. -/
def lift : (A →+* M) ≃ (ColimitPerfection A p hA →+* M) :=
  IsPRadical.liftEquiv (of A p hA) p hA

@[simp]
theorem lift_symm_apply (g : ColimitPerfection A p hA →+* M) :
    (lift hA).symm g = g.comp (of A p hA) :=
  IsPRadical.liftEquiv_symm_apply _ p hA g

/-- Ring maps from the colimit perfection to a perfect ring agree once they agree on `A`; for
other targets in which `x ↦ x ^ p` is injective, use `hom_ext_of_injective_pow`. -/
@[ext]
theorem hom_ext {g₁ g₂ : ColimitPerfection A p hA →+* M}
    (h : g₁.comp (of A p hA) = g₂.comp (of A p hA)) : g₁ = g₂ :=
  hom_ext_of_injective_pow PerfectRing.bijective_frobenius.1 h

@[simp]
theorem lift_comp_of_self (g : ColimitPerfection A p hA →+* M) : lift hA (g.comp (of A p hA)) = g :=
  by simpa only [lift_symm_apply] using (lift hA).apply_symm_apply g

@[simp]
theorem lift_comp_of (g : A →+* M) : (lift hA g).comp (of A p hA) = g :=
  IsPRadical.liftEquiv_comp _ p hA g

@[simp]
theorem lift_of (g : A →+* M) (x : A) : lift hA g (of A p hA x) = g x :=
  RingHom.congr_fun (lift_comp_of g) x

/-- The extension of `g` sends `mk n x`, the `p ^ n`-th root of `x`, to the `p ^ n`-th root of
`g x`. -/
theorem lift_mk_pow_pow (g : A →+* M) (n : ℕ) (x : A) :
    lift hA g (mk A p hA n x) ^ p ^ n = g x := by
  rw [← map_pow, mk_pow_pow, lift_of]

variable (hA) in
/-- **The colimit perfection is the only perfect `p`-radical extension.** If `p = 0` in `A` and
`i : A →+* M` is a `p`-radical map to a perfect ring, then `M` is the colimit perfection of `A`: the
extension of `i` to the colimit perfection is an isomorphism. Mathlib's `PerfectRing.equiv` is the
corresponding statement for rings with an exponential characteristic; here `A` and `M` may be
zero. -/
def equivOfIsPRadical (i : A →+* M) [IsPRadical i p] : ColimitPerfection A p hA ≃+* M :=
  .ofRingHom (lift hA i) (IsPRadical.liftEquiv i p hA (of A p hA))
    ((IsPRadical.liftEquiv i p hA).symm.injective <| by
      rw [IsPRadical.liftEquiv_symm_apply, IsPRadical.liftEquiv_symm_apply, RingHom.comp_assoc,
        IsPRadical.liftEquiv_comp, lift_comp_of, RingHom.id_comp])
    (hom_ext <| by
      rw [RingHom.comp_assoc, lift_comp_of, IsPRadical.liftEquiv_comp, RingHom.id_comp])

/-- The isomorphism from the colimit perfection of `A` to a perfect `p`-radical extension of `A`
restricts to the given map on `A`. -/
@[simp]
theorem equivOfIsPRadical_of (i : A →+* M) [IsPRadical i p] (x : A) :
    equivOfIsPRadical hA i (of A p hA x) = i x :=
  lift_of i x

end Lift

/-! ### Functoriality -/

section Map

variable {A p hA} {B C : Type*} [CommRing B] [CommRing C]

variable (hA) in
/-- The map of colimit perfections induced by a ring map `g : A →+* B`; it sends the class of `x`
in the `n`-th copy of `A` to the class of `g x` in the `n`-th copy of `B`. -/
def map (hB : (p : B) = 0) (g : A →+* B) : ColimitPerfection A p hA →+* ColimitPerfection B p hB :=
  RingHom.IterateColimit.map _ _ g fun x ↦ by rw [powRingHom_apply, powRingHom_apply, map_pow]

/-- The map induced by `g` is the map of iterate colimits induced by `g`, which commutes with the
`p`-th power maps. -/
theorem map_eq_iterateColimit_map (hB : (p : B) = 0) (g : A →+* B) :
    map hA hB g = RingHom.IterateColimit.map (powRingHom A p hA) (powRingHom B p hB) g
      fun x ↦ by rw [powRingHom_apply, powRingHom_apply, map_pow] :=
  (rfl)

@[simp]
theorem map_mk (hB : (p : B) = 0) (g : A →+* B) (n : ℕ) (x : A) :
    map hA hB g (mk A p hA n x) = mk B p hB n (g x) :=
  RingHom.IterateColimit.map_mk _ _ n x

@[simp]
theorem map_of (hB : (p : B) = 0) (g : A →+* B) (x : A) :
    map hA hB g (of A p hA x) = of B p hB (g x) :=
  map_mk hB g 0 x

theorem map_comp_of (hB : (p : B) = 0) (g : A →+* B) :
    (map hA hB g).comp (of A p hA) = (of B p hB).comp g :=
  RingHom.ext (map_of hB g)

/-- A surjective ring homomorphism induces a surjection on colimit perfections
(Bhatt–Scholze 2017, proof of Lemma 3.4 (viii)). -/
theorem map_surjective (hA : (p : A) = 0) (hB : (p : B) = 0) {g : A →+* B}
    (hg : Function.Surjective g) : Function.Surjective (map hA hB g) := by
  rw [map_eq_iterateColimit_map]
  exact RingHom.IterateColimit.map_surjective _ hg

/-- The map induced by `g` is the extension of `of ∘ g`. -/
theorem map_eq_lift (hB : (p : B) = 0) (g : A →+* B) :
    map hA hB g = lift hA ((of B p hB).comp g) :=
  (lift hA).symm_apply_eq.1 (by rw [lift_symm_apply, map_comp_of])

@[simp]
theorem map_id : map hA hA (RingHom.id A) = RingHom.id (ColimitPerfection A p hA) :=
  RingHom.IterateColimit.map_id

theorem map_comp (hB : (p : B) = 0) (hC : (p : C) = 0) (g : A →+* B) (h : B →+* C) :
    map hA hC (h.comp g) = (map hB hC h).comp (map hA hB g) :=
  RingHom.IterateColimit.map_comp _ _ _ _

theorem map_map (hB : (p : B) = 0) (hC : (p : C) = 0) (g : A →+* B) (h : B →+* C)
    (z : ColimitPerfection A p hA) : map hB hC h (map hA hB g z) = map hA hC (h.comp g) z := by
  rw [map_comp hB hC]
  rfl

end Map

/-! ### Localization -/

section Localization

variable {A p hA} {A' : Type*} [CommRing A'] [Algebra A A'] (f : A) [IsLocalization.Away f A']

/-- In a localization `A'` of `A` away from `f`, a relation `f ^ m * a ^ p ^ k = 0` between
elements of `A` becomes the vanishing of `mk n a` after multiplying by a power of `of f`. -/
private theorem of_pow_mul_mk_eq_zero {n k m : ℕ} {a : A} (h : f ^ m * a ^ p ^ k = 0) :
    of A p hA (f ^ m) * mk A p hA n a = 0 := by
  rw [of_eq_mk n, ← map_mul, mk_eq_zero_iff]
  refine ⟨k, ?_⟩
  obtain ⟨e, he⟩ : ∃ e, p ^ (n + k) = e + 1 :=
    Nat.exists_eq_add_one.2 (pow_pos hp.out.pos _)
  calc ((f ^ m) ^ p ^ n * a) ^ p ^ k = (f ^ m) ^ p ^ (n + k) * a ^ p ^ k := by
        rw [mul_pow, ← pow_mul, ← pow_add]
    _ = (f ^ m) ^ e * (f ^ m * a ^ p ^ k) := by rw [he, pow_succ, mul_assoc]
    _ = 0 := by rw [h, mul_zero]

variable (hA' : (p : A') = 0)

/-- **The colimit perfection commutes with localization.** If `A'` is the localization of `A` away
from `f`, then the colimit perfection of `A'` is the localization of the colimit perfection of `A`
away from `of f`. -/
theorem isLocalization_away :
    letI := (map hA hA' (algebraMap A A')).toAlgebra
    IsLocalization.Away (of A p hA f) (ColimitPerfection A' p hA') := by
  let := (map hA hA' (algebraMap A A')).toAlgebra
  have halg (z : ColimitPerfection A p hA) :
      algebraMap (ColimitPerfection A p hA) (ColimitPerfection A' p hA') z =
        map hA hA' (algebraMap A A') z := by
    rw [RingHom.algebraMap_toAlgebra]
  refine IsLocalization.Away.mk _ ?_ (fun z ↦ ?_) (fun z w hzw ↦ ?_)
  · rw [halg, map_of]
    exact (IsLocalization.Away.algebraMap_isUnit f).map _
  · -- Write `z = mk n a'` with `a' * f ^ k = a`; then `z * (of f) ^ k = mk n (a * f ^ (k * e))`,
    -- where `p ^ n = e + 1`.
    obtain ⟨n, a', rfl⟩ := exists_eq_mk z
    obtain ⟨k, a, ha⟩ := IsLocalization.Away.surj f a'
    obtain ⟨e, he⟩ : ∃ e, p ^ n = e + 1 := Nat.exists_eq_add_one.2 (pow_pos hp.out.pos _)
    refine ⟨k, mk A p hA n (a * f ^ (k * e)), ?_⟩
    rw [halg, halg, map_of, map_mk, of_eq_mk n, ← map_pow, ← map_mul]
    congr 1
    rw [map_mul, map_pow, ← ha, he]
    ring
  · -- Reduce to the vanishing of `z - w = mk n a` after mapping to `A'`.
    rw [← sub_eq_zero, ← map_sub] at hzw
    obtain ⟨n, a, ha⟩ := exists_eq_mk (z - w)
    rw [ha, halg, map_mk, mk_eq_zero_iff] at hzw
    obtain ⟨k, hk⟩ := hzw
    rw [← map_pow, IsLocalization.map_eq_zero_iff (Submonoid.powers f)] at hk
    obtain ⟨⟨_, m, rfl⟩, hm⟩ := hk
    refine ⟨m, ?_⟩
    rw [← sub_eq_zero, ← mul_sub, ha, ← map_pow]
    exact of_pow_mul_mk_eq_zero f hm

end Localization

/-! ### Comparison with `PerfectClosure` -/

section PerfectClosure

variable [CharP A p]

/-- For a ring `A` of characteristic `p`, the colimit perfection of `A` is Mathlib's
`PerfectClosure A p`, compatibly with the maps from `A`. -/
def ringEquivPerfectClosure : ColimitPerfection A p hA ≃+* PerfectClosure A p :=
  equivOfIsPRadical hA (PerfectClosure.of A p)

@[simp]
theorem ringEquivPerfectClosure_of (x : A) :
    ringEquivPerfectClosure A p hA (of A p hA x) = PerfectClosure.of A p x :=
  equivOfIsPRadical_of _ x

end PerfectClosure

end ColimitPerfection

end TauCeti
