/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.RepresentationTheory.Coinduced
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.HalfForm
public import TauCeti.RepresentationTheory.LinearCharacter.Basic

/-!
# Induced models of the Heisenberg group and the intertwiners between them

Let `ω` be a bilinear form on a vector space `V` over a field `k`, `H(V)` its Heisenberg group
(`LinearMap.BilinForm.Heisenberg`), with law `(t, v) * (s, w) = (t + s + ω(v, w) / 2, v + w)`, and
`ψ` an additive character of `k` with values in a commutative semiring `K`. For a subspace `A` on
which `ω` vanishes, the elements `(t, a)` with `a ∈ A` form a subgroup `H(A)`
(`LinearMap.BilinForm.heisenbergSubgroup`) with the character `(t, a) ↦ ψ(t)`
(`LinearMap.BilinForm.heisenbergIsotropicChar`). The **induced model** `S_A` is the space of
functions `F : H(V) → K` with `F((t, a) h) = ψ(t) F(h)` for `a ∈ A`, on which `H(V)` acts by right
translation: Mathlib's coinduced representation `Representation.coind` of this character along the
inclusion of `H(A)`. Every central element `(t, 0)` acts on `S_A` by `ψ(t)`, and `S_A` is nonzero
for finite `A`. For a Lagrangian `A` in a finite symplectic space these are the polarized models of
the Heisenberg representation with central character `ψ` (Fintzen–Schwein, Lemma 3.3.4).

For two isotropic subspaces `A` and `B` with `B` finite, averaging over `B` on the left,
`(T_{BA} F)(h) = ∑_{b ∈ B} F((0, b) h)`, maps `S_A` to `S_B` and commutes with right translation
(`LinearMap.BilinForm.heisenbergIntertwiner`). This file proves the normalizations of these
intertwiners:

* `T_{AA}` is multiplication by `|A|`;
* for alternating `ω` with `2 ≠ 0` in `k`, a nontrivial `ψ` and a Lagrangian `A`, the composite
  `T_{AB} T_{BA}` is multiplication by `|A| · |A ∩ B|`.

Consequently, in characteristic zero `T_{BA}` is injective and nonzero when `A` is Lagrangian, and
for two Lagrangians `A` and `B` and coefficients in a field it is a bijective intertwiner, hence an
isomorphism of representations (`Representation.IntertwiningMap.ofBijective`).

## Main definitions

* `LinearMap.BilinForm.heisenbergInducedSpace ω ψ hA`: the space `S_A` of functions on `H(V)`
  that are `ψ`-covariant on the left under `H(A)`.
* `LinearMap.BilinForm.heisenbergInducedModel ω ψ hA`: right translation on `S_A`.
* `LinearMap.BilinForm.heisenbergIntertwiner ψ hA hB`: the averaging intertwiner
  `T_{BA} : S_A → S_B`.

## Main results

* `LinearMap.BilinForm.mem_heisenbergInducedSpace_iff`: the covariance condition.
* `LinearMap.BilinForm.heisenbergInducedModel_inl_apply`: the centre acts on `S_A` by `ψ`.
* `LinearMap.BilinForm.nontrivial_heisenbergInducedSpace`: `S_A` is nonzero for finite `A`.
* `LinearMap.BilinForm.heisenbergIntertwiner_apply`: `T_{BA}` is the left average over `B`.
* `LinearMap.BilinForm.heisenbergIntertwiner_self`: `T_{AA} = |A| · id`.
* `LinearMap.BilinForm.heisenbergIntertwiner_comp_heisenbergIntertwiner`:
  `T_{AB} T_{BA} = |A| · |A ∩ B| · id` for a Lagrangian `A`.
* `LinearMap.BilinForm.heisenbergIntertwiner_injective`,
  `LinearMap.BilinForm.heisenbergIntertwiner_ne_zero`: out of a Lagrangian model, `T_{BA}` is
  injective and nonzero.
* `LinearMap.BilinForm.heisenbergIntertwiner_bijective`: between Lagrangian models, `T_{BA}` is
  bijective.

## References

* M. Neuhauser, *An explicit construction of the metaplectic representation over a finite
  field*, J. Lie Theory 12 (2002), 15–30, Theorem 4.1, for the transverse case as a finite Fourier
  transform.
* J. Fintzen and D. Schwein, *Construction of tame supercuspidal representations in arbitrary
  residue characteristic* (2025), arXiv:2501.18553, Lemma 3.3.4, for the induced models `S_A`.
-/

public section

noncomputable section

open Multiplicative Representation TauCeti
open LinearMap (BilinForm)
open scoped commutatorElement

attribute [local instance] trivialMulDistribMulAction

namespace LinearMap.BilinForm

variable {k V K : Type*} [Field k] [AddCommGroup V] [Module k V] {ω : BilinForm k V}
  {A B : Submodule k V}

section CommSemiring

variable [CommSemiring K] {ψ : AddChar k K}

variable (ω) in
/-- **The induced model space** `S_A`: for a subspace `A` on which `ω` vanishes, the functions
`F : H(V) → K` with `F((t, a) h) = ψ(t) F(h)` for all `t`, all `a ∈ A` and all `h`. It is the space
of Mathlib's coinduced representation of the character `(t, a) ↦ ψ(t)` of `H(A)`
(`LinearMap.BilinForm.heisenbergIsotropicChar`). -/
abbrev heisenbergInducedSpace (ψ : AddChar k K) (hA : A ≤ ω.orthogonal A) :
    Submodule K (ω.Heisenberg → K) :=
  coindV (ω.heisenbergSubgroup A).subtype (ofLinearCharacter (ω.heisenbergIsotropicChar ψ hA))

variable (ω) in
/-- **The induced model** of `H(V)` attached to a subspace `A` on which `ω` vanishes: `H(V)` acts on
the space `S_A` of `LinearMap.BilinForm.heisenbergInducedSpace` by right translation,
`(g · F)(h) = F(h g)`. It is the representation coinduced from the character `(t, a) ↦ ψ(t)` of
`H(A)`. -/
abbrev heisenbergInducedModel (ψ : AddChar k K) (hA : A ≤ ω.orthogonal A) :
    Representation K ω.Heisenberg (ω.heisenbergInducedSpace ψ hA) :=
  coind (ω.heisenbergSubgroup A).subtype (ofLinearCharacter (ω.heisenbergIsotropicChar ψ hA))

/-- **The covariance condition** defining the induced model space: `F` lies in `S_A` exactly when
`F((t, a) h) = ψ(t) F(h)` for every `(t, a)` with `a ∈ A` and every `h`. -/
theorem mem_heisenbergInducedSpace_iff (hA : A ≤ ω.orthogonal A) {F : ω.Heisenberg → K} :
    F ∈ ω.heisenbergInducedSpace ψ hA ↔
      ∀ p : ω.Heisenberg, p.right.toAdd ∈ A → ∀ h, F (p * h) = ψ p.left.toAdd * F h := by
  simp only [mem_coindV, Subtype.forall, Subgroup.coe_subtype, mem_heisenbergSubgroup,
    ofLinearCharacter_apply, heisenbergIsotropicChar_apply]

/-- The induced model acts by right translation. -/
@[simp]
theorem heisenbergInducedModel_apply (hA : A ≤ ω.orthogonal A) (g : ω.Heisenberg)
    (F : ω.heisenbergInducedSpace ψ hA) (h : ω.Heisenberg) :
    ω.heisenbergInducedModel ψ hA g F h = F (h * g) :=
  (rfl)

/-- **The central character of the induced model**: each central element `(t, 0)` acts on `S_A`
by the scalar `ψ(t)`. -/
@[simp]
theorem heisenbergInducedModel_inl_apply (hA : A ≤ ω.orthogonal A) (t : k)
    (F : ω.heisenbergInducedSpace ψ hA) :
    ω.heisenbergInducedModel ψ hA (FactorSet.inl _ (ofAdd t)) F = ψ t • F := by
  ext h
  rw [heisenbergInducedModel_apply, FactorSet.mul_inl,
    (mem_heisenbergInducedSpace_iff hA).1 F.property]
  · simp
  · simp

open scoped Classical in
/-- The covariant function supported on the centre, `(t, v) ↦ ψ(t)` for `v = 0` and `0` otherwise,
lies in the induced model space of the zero subspace. -/
private theorem mem_heisenbergInducedSpace_bot :
    (fun h : ω.Heisenberg ↦ if h.right = 1 then ψ h.left.toAdd else 0) ∈
      ω.heisenbergInducedSpace ψ (bot_le : (⊥ : Submodule k V) ≤ ω.orthogonal ⊥) := by
  rw [mem_heisenbergInducedSpace_iff]
  intro p hp h
  have hp1 : p.right = 1 := by simpa using hp
  simp [hp1, AddChar.map_add_eq_mul]

/-- The left average over `B` of a function in `S_A` lies in `S_B`, for isotropic `B`. -/
private theorem sum_mem_heisenbergInducedSpace [Fintype B] (hA : A ≤ ω.orthogonal A)
    (hB : B ≤ ω.orthogonal B) {F : ω.Heisenberg → K} (hF : F ∈ ω.heisenbergInducedSpace ψ hA) :
    (fun h ↦ ∑ b : B, F (⟨1, ofAdd (b : V)⟩ * h)) ∈ ω.heisenbergInducedSpace ψ hB := by
  rw [mem_heisenbergInducedSpace_iff] at hF ⊢
  intro p hp h
  -- `(0, b) p = (t, 0) (0, b + v)` for `p = (t, v)` with `v ∈ B`, as `ω(b, v) = 0`.
  have key (b : B) : (⟨1, ofAdd (b : V)⟩ : ω.Heisenberg) * p =
      FactorSet.inl _ p.left * ⟨1, ofAdd ((b : V) + p.right.toAdd)⟩ := by
    have hbp : ω b p.right.toAdd = 0 := hB hp _ b.property
    refine FactorSet.Extension.ext ?_ ?_
    · apply toAdd.injective
      simp [hbp]
    · apply toAdd.injective
      simp
  simp_rw [← mul_assoc, key, mul_assoc, hF (FactorSet.inl _ p.left) (by simp)]
  rw [← Finset.mul_sum]
  simp only [FactorSet.inl_left]
  congr 1
  exact Fintype.sum_equiv (Equiv.addRight ⟨p.right.toAdd, hp⟩) _ _ fun b ↦ rfl

variable (ψ) in
/-- **The intertwiner between induced models** `T_{BA} : S_A → S_B` for isotropic `A` and finite
isotropic `B`: the left average `(T_{BA} F)(h) = ∑_{b ∈ B} F((0, b) h)`
(`LinearMap.BilinForm.heisenbergIntertwiner_apply`). It commutes with right translation, so it is
an intertwining map of the induced models. -/
def heisenbergIntertwiner [Finite B] (hA : A ≤ ω.orthogonal A) (hB : B ≤ ω.orthogonal B) :
    (ω.heisenbergInducedModel ψ hA).IntertwiningMap (ω.heisenbergInducedModel ψ hB) :=
  letI := Fintype.ofFinite B
  { toLinearMap :=
      (∑ b : B, LinearMap.funLeft K K ((⟨1, ofAdd (b : V)⟩ : ω.Heisenberg) * ·)).restrict
        fun F hF ↦ by
          simpa [LinearMap.sum_apply] using sum_mem_heisenbergInducedSpace hA hB hF
    isIntertwining' := fun g ↦ by
      ext F h
      simp [LinearMap.sum_apply, mul_assoc] }

/-- **The intertwiner is the left average over `B`**:
`(T_{BA} F)(h) = ∑_{b ∈ B} F((0, b) h)`. -/
@[simp]
theorem heisenbergIntertwiner_apply [Fintype B] (hA : A ≤ ω.orthogonal A)
    (hB : B ≤ ω.orthogonal B) (F : ω.heisenbergInducedSpace ψ hA) (h : ω.Heisenberg) :
    heisenbergIntertwiner ψ hA hB F h = ∑ b : B, F (⟨1, ofAdd (b : V)⟩ * h) := by
  simp only [heisenbergIntertwiner, IntertwiningMap.coe_mk, LinearMap.coe_restrict_apply,
    LinearMap.sum_apply, Finset.sum_apply, LinearMap.funLeft_apply]
  -- The definition sums with the instance `Fintype.ofFinite B`; the two sums agree.
  congr!

/-- **The induced models are nonzero**: for a finite subspace `A` on which `ω` vanishes, `S_A`
contains a function with value `1` at the identity, the left average over `A` of the function
`(t, v) ↦ ψ(t)` for `v = 0` and `0` otherwise. -/
theorem nontrivial_heisenbergInducedSpace [Nontrivial K] [Finite A] (hA : A ≤ ω.orthogonal A) :
    Nontrivial (ω.heisenbergInducedSpace ψ hA) := by
  classical
  have := Fintype.ofFinite A
  refine ⟨heisenbergIntertwiner ψ bot_le hA ⟨_, mem_heisenbergInducedSpace_bot⟩, 0, fun h ↦ ?_⟩
  have h1 := congr_arg (fun F : ω.heisenbergInducedSpace ψ hA ↦ F 1) h
  simp [heisenbergIntertwiner_apply] at h1

/-- **The intertwiner from a model to itself** is multiplication by `|A|`: `T_{AA} = |A| · id`. -/
theorem heisenbergIntertwiner_self [Finite A] (hA : A ≤ ω.orthogonal A) :
    heisenbergIntertwiner ψ hA hA = (Nat.card A : K) • IntertwiningMap.id _ := by
  have := Fintype.ofFinite A
  ext F h
  have hF := (mem_heisenbergInducedSpace_iff hA).1 F.property
  simp only [IntertwiningMap.toLinearMap_apply, heisenbergIntertwiner_apply]
  have h1 (a : A) : F (⟨1, ofAdd (a : V)⟩ * h) = F h := by
    rw [hF _ (by simp)]
    simp
  simp [h1, Nat.card_eq_fintype_card]

end CommSemiring

section IsDomain

variable [CommSemiring K] [IsDomain K] {ψ : AddChar k K}

/-- For a nontrivial `ψ`, alternating `ω` and a subspace `A` with `A^⊥ ≤ A`, the character sum
`∑_{a ∈ A} ψ(ω(b, a))` vanishes for `b ∉ A`. -/
private theorem sum_apply_eq_zero [Fintype A] (hω : ω.IsAlt) (hψ : ψ ≠ 1)
    (hA' : ω.orthogonal A ≤ A) {b : V} (hb : b ∉ A) : ∑ a : A, ψ (ω b a) = 0 := by
  obtain ⟨a₀, ha₀, hba⟩ : ∃ a₀ ∈ A, ω b a₀ ≠ 0 := by
    by_contra! h
    exact hb (hA' fun a ha ↦ by rw [← hω.neg_eq, h a ha, neg_zero])
  obtain ⟨t, ht⟩ := AddChar.ne_one_iff.1 hψ
  let χ : AddChar A K := ψ.compAddMonoidHom ((ω b).domRestrict A).toAddMonoidHom
  have hχ : χ ≠ 1 := AddChar.ne_one_iff.2
    ⟨⟨(t / ω b a₀) • a₀, A.smul_mem _ ha₀⟩, by simpa [χ, div_mul_cancel₀ _ hba] using ht⟩
  classical
  -- The trivial character `1` of `A` is also written `0`.
  have hχ0 : χ ≠ 0 := hχ
  have hsum := χ.sum_eq_ite
  simp only [hχ0, ↓reduceIte] at hsum
  simpa [χ] using hsum

/-- **The composite of two intertwiners**: for alternating `ω` with `2 ≠ 0` in `k`, a nontrivial
`ψ`, a finite Lagrangian `A` (`A ≤ A^⊥` and `A^⊥ ≤ A`) and a finite isotropic `B`, the composite
`T_{AB} T_{BA}` is multiplication by `|A| · |A ∩ B|`. -/
theorem heisenbergIntertwiner_comp_heisenbergIntertwiner [Finite A] [Finite B] (hω : ω.IsAlt)
    (h2 : (2 : k) ≠ 0) (hψ : ψ ≠ 1) (hA : A ≤ ω.orthogonal A) (hA' : ω.orthogonal A ≤ A)
    (hB : B ≤ ω.orthogonal B) :
    (heisenbergIntertwiner ψ hB hA).comp (heisenbergIntertwiner ψ hA hB) =
      ((Nat.card A * Nat.card ↥(A ⊓ B) : ℕ) : K) • IntertwiningMap.id _ := by
  classical
  have := Fintype.ofFinite A
  have := Fintype.ofFinite B
  ext F h
  have hF := (mem_heisenbergInducedSpace_iff hA).1 F.property
  simp only [IntertwiningMap.toLinearMap_apply, IntertwiningMap.comp_apply,
    heisenbergIntertwiner_apply]
  -- Moving `(0, a)` past `(0, b)` produces the phase `ψ(ω(b, a))`.
  have key (a : A) (b : B) : F (⟨1, ofAdd (b : V)⟩ * (⟨1, ofAdd (a : V)⟩ * h)) =
      ψ (ω b a) * F (⟨1, ofAdd (b : V)⟩ * h) := by
    set q : ω.Heisenberg := ⟨1, ofAdd (b : V)⟩
    set p : ω.Heisenberg := ⟨1, ofAdd (a : V)⟩
    have hqp : q * (p * h) = ⁅q, p⁆ * p * (q * h) := by
      rw [commutatorElement_def]
      group
    rw [hqp, hF _ (by simp [hω.heisenberg_commutatorElement_eq_inl h2, p]),
      hω.heisenberg_commutatorElement_eq_inl h2]
    simp [p, q]
  -- Summing the phases over `A` leaves only the `b ∈ A^⊥ = A`.
  have inner (b : B) : ∑ a : A, ψ (ω b a) * F (⟨1, ofAdd (b : V)⟩ * h) =
      if (b : V) ∈ A then (Fintype.card A : K) * F h else 0 := by
    rw [← Finset.sum_mul]
    split_ifs with hb
    · have h0 (a : A) : ω b a = 0 := hA a.property _ hb
      rw [hF _ (by simpa using hb)]
      simp [h0]
    · rw [sum_apply_eq_zero hω hψ hA' hb, zero_mul]
  have hcard : (Finset.univ.filter fun b : B ↦ (b : V) ∈ A).card = Nat.card ↥(A ⊓ B) := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ B) (· ∈ A)).trans
      (Equiv.subtypeEquivRight fun x ↦ by simp [and_comm]))
  simp_rw [key]
  rw [Finset.sum_comm]
  simp_rw [inner]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, hcard]
  simp [Nat.card_eq_fintype_card]
  ring

/-- **The intertwiners out of a Lagrangian model are injective**: for alternating `ω` with
`2 ≠ 0` in `k`, a nontrivial `ψ`, a finite Lagrangian `A`, a finite isotropic `B` and coefficients
of characteristic zero, `T_{BA}` is injective, since `T_{AB} T_{BA} = |A| · |A ∩ B| · id`. -/
theorem heisenbergIntertwiner_injective [CharZero K] [Finite A] [Finite B] (hω : ω.IsAlt)
    (h2 : (2 : k) ≠ 0) (hψ : ψ ≠ 1) (hA : A ≤ ω.orthogonal A) (hA' : ω.orthogonal A ≤ A)
    (hB : B ≤ ω.orthogonal B) : Function.Injective (heisenbergIntertwiner ψ hA hB) := by
  have : Finite ↥(A ⊓ B) := Finite.of_injective _ (Submodule.inclusion_injective inf_le_left)
  have hc : ((Nat.card A * Nat.card ↥(A ⊓ B) : ℕ) : K) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne')
  intro F G hFG
  refine smul_right_injective _ hc ?_
  have := congr(heisenbergIntertwiner ψ hB hA $hFG)
  simpa [← IntertwiningMap.comp_apply,
    heisenbergIntertwiner_comp_heisenbergIntertwiner hω h2 hψ hA hA' hB] using this

/-- **The intertwiners out of a Lagrangian model are nonzero**, under the hypotheses of
`LinearMap.BilinForm.heisenbergIntertwiner_injective`, since the induced model `S_A` is nonzero. -/
theorem heisenbergIntertwiner_ne_zero [CharZero K] [Finite A] [Finite B] (hω : ω.IsAlt)
    (h2 : (2 : k) ≠ 0) (hψ : ψ ≠ 1) (hA : A ≤ ω.orthogonal A) (hA' : ω.orthogonal A ≤ A)
    (hB : B ≤ ω.orthogonal B) : heisenbergIntertwiner ψ hA hB ≠ 0 := by
  have := nontrivial_heisenbergInducedSpace (ψ := ψ) hA
  obtain ⟨F, hF⟩ := exists_ne (0 : ω.heisenbergInducedSpace ψ hA)
  intro h0
  refine hF ((heisenbergIntertwiner_injective hω h2 hψ hA hA' hB) ?_)
  simp [h0]

end IsDomain

section Field

variable [Field K] [CharZero K] {ψ : AddChar k K}

/-- **The intertwiners between Lagrangian models are bijective**: for alternating `ω` with `2 ≠ 0`
in `k`, a nontrivial `ψ`, two finite Lagrangians `A` and `B` and coefficients in a field of
characteristic zero, the intertwiner `T_{BA}` is a bijection `S_A → S_B`, with inverse
`(|B| · |B ∩ A|)⁻¹ T_{AB}`. -/
theorem heisenbergIntertwiner_bijective [Finite A] [Finite B] (hω : ω.IsAlt) (h2 : (2 : k) ≠ 0)
    (hψ : ψ ≠ 1) (hA : A ≤ ω.orthogonal A) (hA' : ω.orthogonal A ≤ A) (hB : B ≤ ω.orthogonal B)
    (hB' : ω.orthogonal B ≤ B) : Function.Bijective (heisenbergIntertwiner ψ hA hB) := by
  refine ⟨heisenbergIntertwiner_injective hω h2 hψ hA hA' hB, fun G ↦ ?_⟩
  have : Finite ↥(B ⊓ A) := Finite.of_injective _ (Submodule.inclusion_injective inf_le_left)
  have hc : ((Nat.card B * Nat.card ↥(B ⊓ A) : ℕ) : K) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne')
  refine ⟨((Nat.card B * Nat.card ↥(B ⊓ A) : ℕ) : K)⁻¹ • heisenbergIntertwiner ψ hB hA G, ?_⟩
  rw [map_smul, ← IntertwiningMap.comp_apply,
    heisenbergIntertwiner_comp_heisenbergIntertwiner hω h2 hψ hB hB' hA,
    IntertwiningMap.smul_apply, IntertwiningMap.id_apply, smul_smul, inv_mul_cancel₀ hc, one_smul]

end Field

end LinearMap.BilinForm
