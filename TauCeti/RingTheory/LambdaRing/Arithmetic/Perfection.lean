/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Colimit.Ring.PNatColimit
public import TauCeti.RingTheory.LambdaRing.Arithmetic.Basic

import TauCeti.Data.PNat.PrimesLift

/-!
# Arithmetic perfection

An arithmetic `Λ`-structure on a commutative ring `A` is *perfect* if every Adams operation `ψ_n`
is bijective (`TauCeti.ArithmeticLambdaStructure.IsPerfect`). The *arithmetic perfection*
`A^perf` of a `Λ`-ring `A` (`TauCeti.ArithmeticLambdaStructure.Perfection`) is the colimit of
copies of `A` indexed by the positive integers ordered by divisibility, the transition map from
the `m`-th to the `(m * k)`-th copy being `ψ_k`; this is `MonoidHom.PNatColimit` for the action of
`ℕ+` by Adams operations. Writing `mk n a` for the class of `a` in the `n`-th copy, it is the
element `ψ_n⁻¹ a`: thus `mk (m * k) (ψ_k a) = mk m a`, and `of = mk 1` is the canonical map
`A → A^perf`.

Since the Adams operations are `Λ`-maps, the coaction of `A` induces a `Λ`-structure on `A^perf`
(`TauCeti.ArithmeticLambdaStructure.perfection`) with `s(mk n a) = W(mk n)(s(a))`, for which every
`mk n` is a `Λ`-map. Its Adams operations act stagewise, `ψ_k (mk n a) = mk n (ψ_k a)`, and are
inverted by the shift `mk n a ↦ mk (n * k) a`, so `A^perf` is perfect. The map `A → A^perf` is
initial among `Λ`-maps to perfect `Λ`-rings: restriction along it is a bijection from `Λ`-maps
`A^perf → B` to `Λ`-maps `A → B` for every perfect `B`, whose inverse sends `f` to
`mk n a ↦ ψ_n⁻¹ (f a)` (`TauCeti.ArithmeticLambdaStructure.Perfection.lift`). It is natural in
`A` and in `B`. Finally `A → A^perf` is bijective exactly when `A` is perfect.

Arithmetic perfection is not characteristic `p` perfection: on `ℤ` every Adams operation is the
identity, so `ℤ` is perfect and is its own arithmetic perfection.

## Main definitions

* `TauCeti.ArithmeticLambdaStructure.IsPerfect`: every Adams operation is bijective.
* `TauCeti.ArithmeticLambdaStructure.IsPerfect.adamsEquiv`: the Adams operations of a perfect
  `Λ`-structure, as ring automorphisms.
* `TauCeti.ArithmeticLambdaStructure.Perfection`: the arithmetic perfection `A^perf`.
* `TauCeti.ArithmeticLambdaStructure.perfection`: its `Λ`-structure.
* `TauCeti.ArithmeticLambdaStructure.Perfection.mkHom`, `...Perfection.ofHom`: the maps from the
  stages, as `Λ`-maps.
* `TauCeti.ArithmeticLambdaStructure.Perfection.desc`: the `Λ`-map out of `A^perf` induced by a
  compatible family of `Λ`-maps out of the stages.
* `TauCeti.ArithmeticLambdaStructure.Perfection.lift`: the universal property.
* `TauCeti.ArithmeticLambdaStructure.Perfection.map`: functoriality in `Λ`-maps.

## Main results

* `TauCeti.ArithmeticLambdaStructure.isPerfect_iff_prime`: it suffices that the Adams operations
  at the primes are bijective.
* `TauCeti.ArithmeticLambdaStructure.isPerfect_perfection`: `A^perf` is perfect.
* `TauCeti.ArithmeticLambdaStructure.Perfection.adamsEquiv_symm_mk`: the inverse of `ψ_k` on
  `A^perf` is the shift `mk n a ↦ mk (n * k) a`.
* `TauCeti.ArithmeticLambdaStructure.Perfection.of_bijective_iff`: `A → A^perf` is bijective
  exactly when `A` is perfect.

## References

* F. Wagner, *q-Witt vectors and q-Hodge complexes*, arXiv:2410.23078v5, Remark 2.47 and its
  footnote, p. 32.
* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022),
  Remark 2.27, for the analogous perfection of a `δ`-ring.

The construction of the structure on the colimit and the proof of its universal property follow
the direct perfection `TauCeti.DeltaRing.ColimPerfection` of a `δ`-ring.
-/

public section

noncomputable section

namespace TauCeti

open MonoidHom (PNatColimit)

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]

namespace ArithmeticLambdaStructure

/-- Applying two coefficient maps to a big Witt vector in succession applies their composite. -/
private theorem map_map {R R' R'' : Type*} [CommRing R] [CommRing R'] [CommRing R'']
    {S : BigWitt.TruncationSet} (g : R' →+* R'') (f : R →+* R') (x : BigWittVector S R) :
    BigWittVector.map g (BigWittVector.map f x) = BigWittVector.map (g.comp f) x := by
  rw [BigWittVector.map_comp, RingHom.comp_apply]

/-- `W(g)(s(ψ_n a)) = W(g ∘ ψ_n)(s(a))`, since `ψ_n` is a `Λ`-map. -/
private theorem map_coaction_adams {Λ : ArithmeticLambdaStructure A} (g : A →+* B) (n : ℕ+)
    (a : A) : BigWittVector.map g (Λ.coaction (Λ.adams n a)) =
      BigWittVector.map (g.comp (Λ.adams n)) (Λ.coaction a) := by
  rw [coaction_adams, ← map_adams_coaction, map_map]

/-! ### Perfect `Λ`-structures -/

/-- A `Λ`-structure is **perfect** if every Adams operation `ψ_n` is bijective. -/
def IsPerfect (Λ : ArithmeticLambdaStructure A) : Prop :=
  ∀ n, Function.Bijective (Λ.adams n)

variable {Λ : ArithmeticLambdaStructure A}

/-- A `Λ`-structure is perfect exactly when all its Adams operations are bijective. -/
theorem isPerfect_iff : Λ.IsPerfect ↔ ∀ n, Function.Bijective (Λ.adams n) :=
  Iff.rfl

/-- The Adams operations of a perfect `Λ`-structure are bijective. -/
theorem IsPerfect.bijective (h : Λ.IsPerfect) (n : ℕ+) : Function.Bijective (Λ.adams n) :=
  h n

/-- A `Λ`-structure is perfect as soon as its Adams operations at the primes are bijective. -/
theorem isPerfect_iff_prime :
    Λ.IsPerfect ↔ ∀ p : ℕ+, p.Prime → Function.Bijective (Λ.adams p) := by
  refine ⟨fun h p _ ↦ h p, fun h n ↦ ?_⟩
  have hn : n ∈ Submonoid.closure {p : ℕ+ | p.Prime} := by simp [PNat.closure_setOf_prime]
  induction hn using Submonoid.closure_induction with
  | mem p hp => exact h p hp
  | one => simpa using Function.bijective_id
  | mul m n _ _ hm hn =>
    have hmn : ⇑(Λ.adams (m * n)) = Λ.adams m ∘ Λ.adams n :=
      funext fun a ↦ (Λ.adams_adams m n a).symm
    exact hmn ▸ hm.comp hn

namespace IsPerfect

variable (h : Λ.IsPerfect)

/-- The Adams operation `ψ_n` of a perfect `Λ`-structure, as a ring automorphism. -/
def adamsEquiv (n : ℕ+) : A ≃+* A :=
  RingEquiv.ofBijective (Λ.adams n) (h n)

@[simp]
theorem adamsEquiv_apply (n : ℕ+) (a : A) : h.adamsEquiv n a = Λ.adams n a :=
  (rfl)

@[simp]
theorem adams_adamsEquiv_symm (n : ℕ+) (a : A) : Λ.adams n ((h.adamsEquiv n).symm a) = a :=
  (h.adamsEquiv n).apply_symm_apply a

@[simp]
theorem adamsEquiv_symm_adams (n : ℕ+) (a : A) : (h.adamsEquiv n).symm (Λ.adams n a) = a :=
  (h.adamsEquiv n).symm_apply_apply a

/-- `ψ_{m * k}⁻¹ ∘ ψ_k = ψ_m⁻¹`. -/
@[simp]
theorem adamsEquiv_symm_mul_adams (m k : ℕ+) (a : A) :
    (h.adamsEquiv (m * k)).symm (Λ.adams k a) = (h.adamsEquiv m).symm a := by
  rw [RingEquiv.symm_apply_eq, adamsEquiv_apply, mul_comm, ← Λ.adams_adams,
    adams_adamsEquiv_symm]

/-- The inverse `ψ_n⁻¹` of an Adams operation of a perfect `Λ`-structure is a `Λ`-map. -/
def adamsInvHom (n : ℕ+) : ArithmeticLambdaHom Λ Λ where
  __ := ((h.adamsEquiv n).symm : A →+* A)
  map_coaction' a := by
    -- write `a = ψ_n c` and use that `ψ_n` is a `Λ`-map
    obtain ⟨c, rfl⟩ := (h n).2 a
    have hc : ((h.adamsEquiv n).symm : A →+* A).comp (Λ.adams n) = RingHom.id A :=
      RingHom.ext (h.adamsEquiv_symm_adams n)
    rw [map_coaction_adams, hc, BigWittVector.map_id]
    simp

@[simp]
theorem coe_adamsInvHom (n : ℕ+) : ⇑(h.adamsInvHom n) = (h.adamsEquiv n).symm :=
  (rfl)

end IsPerfect

/-! ### The arithmetic perfection -/

variable (Λ) in
/-- The **arithmetic perfection** `A^perf` of a `Λ`-ring `A`: the colimit of copies of `A`
indexed by the positive integers ordered by divisibility, with transition maps the Adams
operations `ψ_k` from the `m`-th to the `(m * k)`-th copy. Its `Λ`-structure is
`TauCeti.ArithmeticLambdaStructure.perfection`. -/
abbrev Perfection : Type _ :=
  Λ.adamsMonoidHom.PNatColimit

namespace Perfection

/-- The class of `ψ_k a` in the `(m * k)`-th copy of `A` is the class of `a` in the `m`-th. -/
@[simp]
theorem mk_mul_adams (m k : ℕ+) (a : A) :
    PNatColimit.mk Λ.adamsMonoidHom (m * k) (Λ.adams k a) =
      PNatColimit.mk Λ.adamsMonoidHom m a := by
  rw [← adamsMonoidHom_apply]
  exact PNatColimit.mk_mul_apply m k a

/-- The class of `ψ_k a` in the `k`-th copy of `A` is the class of `a` in the first. -/
@[simp]
theorem mk_adams (k : ℕ+) (a : A) :
    PNatColimit.mk Λ.adamsMonoidHom k (Λ.adams k a) = PNatColimit.of Λ.adamsMonoidHom a := by
  rw [← adamsMonoidHom_apply]
  exact PNatColimit.mk_apply k a

end Perfection

variable (Λ) in
/-- The coaction of the arithmetic perfection, `s(mk n a) = W(mk n)(s(a))`. -/
private def perfectionCoaction : Λ.Perfection →+* BigWittVector ⊤ Λ.Perfection :=
  PNatColimit.lift _
    (fun n ↦ (BigWittVector.map (PNatColimit.mk Λ.adamsMonoidHom n)).comp Λ.coaction)
    fun m k a ↦ by
      rw [RingHom.comp_apply, RingHom.comp_apply, adamsMonoidHom_apply, map_coaction_adams,
        ← adamsMonoidHom_apply, PNatColimit.mk_mul_comp_eq_mk]

private theorem perfectionCoaction_mk (n : ℕ+) (a : A) :
    perfectionCoaction Λ (PNatColimit.mk _ n a) =
      BigWittVector.map (PNatColimit.mk Λ.adamsMonoidHom n) (Λ.coaction a) := by
  rw [perfectionCoaction, PNatColimit.lift_mk, RingHom.comp_apply]

variable (Λ) in
/-- The `Λ`-structure of the arithmetic perfection `A^perf`, whose coaction is
`s(mk n a) = W(mk n)(s(a))`. -/
def perfection : ArithmeticLambdaStructure Λ.Perfection where
  coaction := perfectionCoaction Λ
  coeff_one_coaction z := by
    obtain ⟨n, a, rfl⟩ := PNatColimit.exists_eq_mk z
    rw [perfectionCoaction_mk, BigWittVector.coeff_map, coeff_one_coaction]
  map_coaction_coaction z := by
    obtain ⟨n, a, rfl⟩ := PNatColimit.exists_eq_mk z
    have hcomp : (perfectionCoaction Λ).comp (PNatColimit.mk Λ.adamsMonoidHom n) =
        (BigWittVector.map (PNatColimit.mk Λ.adamsMonoidHom n)).comp Λ.coaction :=
      RingHom.ext (perfectionCoaction_mk n)
    rw [perfectionCoaction_mk, BigWittVector.comul_map, ← map_coaction_coaction, map_map, hcomp,
      ← map_map]

@[simp]
theorem perfection_coaction_mk (n : ℕ+) (a : A) :
    Λ.perfection.coaction (PNatColimit.mk _ n a) =
      BigWittVector.map (PNatColimit.mk Λ.adamsMonoidHom n) (Λ.coaction a) :=
  perfectionCoaction_mk n a

@[simp]
theorem perfection_coaction_of (a : A) :
    Λ.perfection.coaction (PNatColimit.of _ a) =
      BigWittVector.map (PNatColimit.of Λ.adamsMonoidHom) (Λ.coaction a) := by
  rw [← PNatColimit.mk_one, perfection_coaction_mk]

namespace Perfection

variable (Λ) in
/-- The map `a ↦ mk n a` from the `n`-th stage to the arithmetic perfection, as a `Λ`-map. -/
def mkHom (n : ℕ+) : ArithmeticLambdaHom Λ Λ.perfection where
  __ := PNatColimit.mk Λ.adamsMonoidHom n
  map_coaction' a := (perfection_coaction_mk n a).symm

@[simp]
theorem coe_mkHom (n : ℕ+) : ⇑(mkHom Λ n) = PNatColimit.mk Λ.adamsMonoidHom n :=
  (rfl)

variable (Λ) in
/-- The canonical map `A → A^perf`, as a `Λ`-map. -/
def ofHom : ArithmeticLambdaHom Λ Λ.perfection :=
  mkHom Λ 1

@[simp]
theorem coe_ofHom : ⇑(ofHom Λ) = PNatColimit.of Λ.adamsMonoidHom := by
  rw [ofHom, coe_mkHom, PNatColimit.mk_one]

end Perfection

/-- The Adams operations of the arithmetic perfection act stagewise. -/
@[simp]
theorem perfection_adams_mk (k n : ℕ+) (a : A) :
    Λ.perfection.adams k (PNatColimit.mk _ n a) = PNatColimit.mk Λ.adamsMonoidHom n (Λ.adams k a) :=
  ((Perfection.mkHom Λ n).map_adams k a).symm

@[simp]
theorem perfection_adams_of (k : ℕ+) (a : A) :
    Λ.perfection.adams k (PNatColimit.of _ a) = PNatColimit.of Λ.adamsMonoidHom (Λ.adams k a) := by
  rw [← PNatColimit.mk_one, perfection_adams_mk]

variable (Λ) in
/-- **The arithmetic perfection is perfect.** The Adams operation `ψ_k` of `A^perf` is the
automorphism of the colimit induced by `ψ_k`, whose inverse is the shift
`mk n a ↦ mk (n * k) a`. -/
theorem isPerfect_perfection : Λ.perfection.IsPerfect := fun k ↦ by
  have hk : ⇑(Λ.perfection.adams k) = PNatColimit.ringEquiv Λ.adamsMonoidHom k := by
    funext z
    obtain ⟨n, a, rfl⟩ := PNatColimit.exists_eq_mk z
    simp
  exact hk ▸ (PNatColimit.ringEquiv Λ.adamsMonoidHom k).bijective

namespace Perfection

/-- The inverse of the Adams operation `ψ_k` of `A^perf` is the shift `mk n a ↦ mk (n * k) a`. -/
@[simp]
theorem adamsEquiv_symm_mk (k n : ℕ+) (a : A) :
    ((isPerfect_perfection Λ).adamsEquiv k).symm (PNatColimit.mk _ n a) =
      PNatColimit.mk Λ.adamsMonoidHom (n * k) a := by
  rw [RingEquiv.symm_apply_eq, IsPerfect.adamsEquiv_apply, perfection_adams_mk, mk_mul_adams]

@[simp]
theorem adamsEquiv_symm_of (k : ℕ+) (a : A) :
    ((isPerfect_perfection Λ).adamsEquiv k).symm (PNatColimit.of _ a) =
      PNatColimit.mk Λ.adamsMonoidHom k a := by
  rw [← PNatColimit.mk_one, adamsEquiv_symm_mk, one_mul]

/-- **Perfect `Λ`-rings are their own perfection**: the canonical map `A → A^perf` is bijective
exactly when `A` is perfect. -/
theorem of_bijective_iff : Function.Bijective (PNatColimit.of Λ.adamsMonoidHom) ↔ Λ.IsPerfect := by
  simp only [PNatColimit.of_bijective_iff, adamsMonoidHom_apply, IsPerfect]

variable {Λ' : ArithmeticLambdaStructure B} {Λ'' : ArithmeticLambdaStructure C}

/-- A ring map out of `A^perf` is compatible with the coactions as soon as its composite with each
stage map is a `Λ`-map. -/
private theorem map_coaction_of_comp_mk (g : Λ.Perfection →+* B)
    (F : ℕ+ → ArithmeticLambdaHom Λ Λ')
    (hF : ∀ n, g.comp (PNatColimit.mk Λ.adamsMonoidHom n) = F n) (z : Λ.Perfection) :
    BigWittVector.map g (Λ.perfection.coaction z) = Λ'.coaction (g z) := by
  obtain ⟨n, a, rfl⟩ := PNatColimit.exists_eq_mk z
  rw [perfection_coaction_mk, map_map, hF, (F n).map_coaction, ← RingHom.comp_apply g, hF,
    RingHom.coe_coe]

/-! ### The universal property -/

/-- **Compatible families of `Λ`-maps descend to `A^perf`.** A family of `Λ`-maps `F n : A → B`
with `F (m * k) ∘ ψ_k = F m` induces a `Λ`-map `A^perf → B` sending `mk n a` to `F n a`. -/
def desc (F : ℕ+ → ArithmeticLambdaHom Λ Λ')
    (hF : ∀ m k a, F (m * k) (Λ.adams k a) = F m a) : ArithmeticLambdaHom Λ.perfection Λ' where
  toRingHom := PNatColimit.lift _ (fun n ↦ F n) fun m k a ↦ by
    rw [adamsMonoidHom_apply, RingHom.coe_coe, RingHom.coe_coe, hF]
  map_coaction' := map_coaction_of_comp_mk _ F fun n ↦ RingHom.ext (PNatColimit.lift_mk _ _ n)

@[simp]
theorem desc_mk (F : ℕ+ → ArithmeticLambdaHom Λ Λ')
    (hF : ∀ m k a, F (m * k) (Λ.adams k a) = F m a) (n : ℕ+) (a : A) :
    desc F hF (PNatColimit.mk _ n a) = F n a :=
  PNatColimit.lift_mk _ _ n a

/-- `Λ`-maps out of `A^perf` agree once they agree on every stage. -/
@[ext]
theorem hom_ext {g₁ g₂ : ArithmeticLambdaHom Λ.perfection Λ'}
    (h : ∀ n a, g₁ (PNatColimit.mk Λ.adamsMonoidHom n a) = g₂ (PNatColimit.mk _ n a)) :
    g₁ = g₂ :=
  ArithmeticLambdaHom.ext fun z ↦ by
    obtain ⟨n, a, rfl⟩ := PNatColimit.exists_eq_mk z
    exact h n a

/-- **The universal property of the arithmetic perfection.** For a perfect `Λ`-ring `B`,
restriction along the canonical map `A → A^perf` is a bijection from `Λ`-maps `A^perf → B` to
`Λ`-maps `A → B`. Its inverse extends `f : A → B` to `mk n a ↦ ψ_n⁻¹ (f a)`. -/
def lift (h : Λ'.IsPerfect) : ArithmeticLambdaHom Λ Λ' ≃ ArithmeticLambdaHom Λ.perfection Λ' where
  toFun f := desc (fun n ↦ (h.adamsInvHom n).comp f) fun m k a ↦ by
    rw [ArithmeticLambdaHom.comp_apply, ArithmeticLambdaHom.comp_apply, f.map_adams,
      IsPerfect.coe_adamsInvHom, IsPerfect.coe_adamsInvHom, IsPerfect.adamsEquiv_symm_mul_adams]
  invFun g := g.comp (ofHom Λ)
  left_inv f := by
    ext a
    rw [ArithmeticLambdaHom.comp_apply, coe_ofHom, ← PNatColimit.mk_one, desc_mk,
      ArithmeticLambdaHom.comp_apply, IsPerfect.coe_adamsInvHom, RingEquiv.symm_apply_eq,
      IsPerfect.adamsEquiv_apply, adams_one, RingHom.id_apply]
  right_inv g := by
    ext n a
    -- `g (of a) = g (ψ_n (mk n a)) = ψ_n (g (mk n a))`
    rw [desc_mk, ArithmeticLambdaHom.comp_apply, ArithmeticLambdaHom.comp_apply, coe_ofHom,
      IsPerfect.coe_adamsInvHom, RingEquiv.symm_apply_eq, IsPerfect.adamsEquiv_apply,
      ← g.map_adams, perfection_adams_mk, mk_adams]

@[simp]
theorem lift_mk (h : Λ'.IsPerfect) (f : ArithmeticLambdaHom Λ Λ') (n : ℕ+) (a : A) :
    lift h f (PNatColimit.mk _ n a) = (h.adamsEquiv n).symm (f a) := by
  rw [lift, Equiv.coe_fn_mk, desc_mk, ArithmeticLambdaHom.comp_apply, IsPerfect.coe_adamsInvHom]

@[simp]
theorem lift_symm_apply (h : Λ'.IsPerfect) (g : ArithmeticLambdaHom Λ.perfection Λ') :
    (lift h).symm g = g.comp (ofHom Λ) :=
  (rfl)

@[simp]
theorem lift_of (h : Λ'.IsPerfect) (f : ArithmeticLambdaHom Λ Λ') (a : A) :
    lift h f (PNatColimit.of _ a) = f a := by
  rw [← coe_ofHom, ← ArithmeticLambdaHom.comp_apply, ← lift_symm_apply h, Equiv.symm_apply_apply]

/-! ### Functoriality -/

/-- The `Λ`-map `A^perf → B^perf` induced by a `Λ`-map `f : A → B`, applying `f` in every
stage. -/
def map (f : ArithmeticLambdaHom Λ Λ') : ArithmeticLambdaHom Λ.perfection Λ'.perfection where
  toRingHom := PNatColimit.map _ _ (f : A →+* B) fun k a ↦ by simp
  map_coaction' := map_coaction_of_comp_mk _ (fun n ↦ (mkHom Λ' n).comp f) fun n ↦
    RingHom.ext fun a ↦ by
      rw [RingHom.comp_apply, PNatColimit.map_mk, RingHom.coe_coe, RingHom.coe_coe,
        ArithmeticLambdaHom.comp_apply, coe_mkHom]

@[simp]
theorem map_mk (f : ArithmeticLambdaHom Λ Λ') (n : ℕ+) (a : A) :
    map f (PNatColimit.mk _ n a) = PNatColimit.mk Λ'.adamsMonoidHom n (f a) :=
  PNatColimit.map_mk _ _ n a

@[simp]
theorem map_of (f : ArithmeticLambdaHom Λ Λ') (a : A) :
    map f (PNatColimit.of _ a) = PNatColimit.of Λ'.adamsMonoidHom (f a) :=
  PNatColimit.map_of _ _ a

variable (Λ) in
@[simp]
theorem map_id : map (ArithmeticLambdaHom.id Λ) = ArithmeticLambdaHom.id Λ.perfection := by
  ext n a
  simp

theorem map_comp (g : ArithmeticLambdaHom Λ' Λ'') (f : ArithmeticLambdaHom Λ Λ') :
    map (g.comp f) = (map g).comp (map f) := by
  ext n a
  simp

/-- The universal property is natural in the source. -/
theorem lift_comp_map (h : Λ''.IsPerfect) (g : ArithmeticLambdaHom Λ' Λ'')
    (f : ArithmeticLambdaHom Λ Λ') : lift h (g.comp f) = (lift h g).comp (map f) := by
  ext n a
  simp

/-- The universal property is natural in the perfect target. -/
theorem comp_lift (h' : Λ'.IsPerfect) (h'' : Λ''.IsPerfect) (g : ArithmeticLambdaHom Λ' Λ'')
    (f : ArithmeticLambdaHom Λ Λ') : g.comp (lift h' f) = lift h'' (g.comp f) := by
  ext n a
  rw [ArithmeticLambdaHom.comp_apply, lift_mk, lift_mk, eq_comm, RingEquiv.symm_apply_eq,
    IsPerfect.adamsEquiv_apply, ← g.map_adams, IsPerfect.adams_adamsEquiv_symm,
    ArithmeticLambdaHom.comp_apply]

end Perfection

end ArithmeticLambdaStructure

end TauCeti
