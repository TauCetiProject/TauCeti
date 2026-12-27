/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SubgroupCharSum
public import TauCeti.RepresentationTheory.Symmetric.SignCharacter
public import TauCeti.RepresentationTheory.Symmetric.TensorAction.Basic

/-!
# How faithfully the symmetric group acts on a tensor power

The symmetric group `S_d` acts on `(Rⁿ)^{⊗d}` by permuting tensor factors, and that action
extends to an algebra map `R[S_d] → End((Rⁿ)^{⊗d})`.  Over a nontrivial commutative semiring,
the algebra map is injective **exactly** when `d ≤ n`.

For `n < d` the sums of the even and odd permutations act alike, although the identity has
coefficient `1` in the first sum and `0` in the second.  Each monomial basis vector repeats a
factor, so some transposition fixes it.  Right multiplication by that transposition pairs each
even permutation with an odd one acting the same way on this vector.

Over a commutative ring we can subtract the two sums: the full antisymmetrizer
`∑_σ sgn(σ) σ` acts as `0` for `n < d`, and is nonzero when the ring is nontrivial.
This is why Schur--Weyl duality is stated for the *image* of `R[S_d]` in
`End((Rⁿ)^{⊗d})` rather than for `R[S_d]` itself.  More generally, the signed sum over any
subgroup containing all transpositions of more than `n` tensor places acts as `0`, which puts the
signed Murphy elements whose first row is longer than `n` in the kernel.

Over a nontrivial commutative semiring, the group-level question has a different, coarser answer,
recorded here as well: the permutation representation itself is faithful as soon as `Rⁿ` has two
independent coordinate directions with which to tell tensor slots apart, that is, exactly when
`2 ≤ n` or `d ≤ 1`.

Both answers are read off the monomial basis `tensorPowerBasis` of `(Rⁿ)^{⊗d}`, indexed by the
functions `Fin d → Fin n`, on which a permutation acts by precomposition with its inverse.

## Main results

* `TauCeti.permTensorAction_tensorPowerBasis`: a permutation acts on the monomial basis by
  precomposition with its inverse.
* `TauCeti.permTensorActionAlgHom_subgroupCharSum_sign_eq_zero`: the signed sum over a subgroup
  containing every transposition of more than `n` tensor places acts by zero, over every
  commutative ring.
* `TauCeti.permTensorActionAlgHom_injective_iff`: over a nontrivial commutative semiring, the
  algebra map `R[S_d] → End((Rⁿ)^{⊗d})` is injective if and only if `d ≤ n`.
* `TauCeti.permTensorAction_injective_iff`: the permutation representation itself is faithful if
  and only if `2 ≤ n` or `d ≤ 1`.
-/

public section

open scoped TensorProduct

universe u

namespace TauCeti

section CommSemiring

variable (R : Type u) (n d : ℕ) [CommSemiring R]

variable {R n d}

/-- An injective index function makes the monomial basis read the coefficients of a group-algebra
element off the image of its basis vector: this is the mechanism behind faithfulness. -/
theorem repr_permTensorActionAlgHom_tensorPowerBasis_of_injective
    (a : MonoidAlgebra R (Equiv.Perm (Fin d))) {f : Fin d → Fin n} (hf : Function.Injective f)
    (ρ : Equiv.Perm (Fin d)) :
    (tensorPowerBasis R n d).repr
        (permTensorActionAlgHom R n d a (tensorPowerBasis R n d f))
        (fun i => f (ρ.symm i)) = a.coeff ρ := by
  -- The only permutation carrying `f` to `f ∘ ρ⁻¹` is `ρ`.
  have hρ : (Finset.univ.filter fun σ : Equiv.Perm (Fin d) => ∀ k, f (ρ.symm (σ k)) = f k) =
      {ρ} := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun h => Equiv.ext fun k => ?_, fun h k => by simp [h]⟩
    simpa using congrArg ρ (hf (h k))
  rw [repr_permTensorActionAlgHom_tensorPowerBasis, hρ, Finset.sum_singleton]

/-- **Faithfulness of the symmetric-group image.**  If the tensor degree does not exceed the
dimension, the algebra map `R[S_d] → End((Rⁿ)^{⊗d})` is injective. -/
theorem permTensorActionAlgHom_injective_of_le (h : d ≤ n) :
    Function.Injective (permTensorActionAlgHom R n d) := by
  intro a b hab
  rw [← MonoidAlgebra.coeff_inj]
  ext ρ
  rw [← repr_permTensorActionAlgHom_tensorPowerBasis_of_injective a (Fin.castLE_injective h) ρ,
    ← repr_permTensorActionAlgHom_tensorPowerBasis_of_injective b (Fin.castLE_injective h) ρ, hab]

variable (R) in
private theorem exists_swap_fixing_tensorPowerBasis (f : Fin d → Fin n) {X : Finset (Fin d)}
    (hX : n < X.card) :
    ∃ i ∈ X, ∃ j ∈ X, i ≠ j ∧
      permTensorAction R n d (Equiv.swap i j) (tensorPowerBasis R n d f) =
        tensorPowerBasis R n d f := by
  obtain ⟨i, hi, j, hj, hij, hfij⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (t := Finset.univ) (by simpa using hX) (f := f) fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)
  refine ⟨i, hi, j, hj, hij, ?_⟩
  rw [permTensorAction_tensorPowerBasis, Equiv.symm_swap]
  exact congrArg _ (funext (Equiv.apply_swap_eq_self hfij))

/-- **Non-faithfulness above the threshold.**  If `n < d`, the algebra map over a nontrivial
commutative semiring is not injective: it identifies the sums of even and odd permutations. -/
theorem permTensorActionAlgHom_not_injective_of_lt [Nontrivial R] (h : n < d) :
    ¬Function.Injective (permTensorActionAlgHom R n d) := by
  classical
  intro hinj
  let a (s : ℤˣ) := ∑ σ : Equiv.Perm (Fin d) with Equiv.Perm.sign σ = s,
    MonoidAlgebra.of R _ σ
  have heq : a 1 = a (-1) := by
    apply hinj
    refine (tensorPowerBasis R n d).ext fun f => ?_
    obtain ⟨i, -, j, -, hij, hfix⟩ :=
      exists_swap_fixing_tensorPowerBasis R f (X := Finset.univ) (by simpa using h)
    simp only [a, map_sum, permTensorActionAlgHom_of, LinearMap.sum_apply]
    refine Finset.sum_equiv (Equiv.mulRight (Equiv.swap i j)) ?_ ?_
    · intro σ
      simp [Equiv.Perm.sign_swap hij]
    · intro σ _
      rw [Equiv.coe_mulRight, map_mul, mul_apply_eq_comp, hfix]
  have hone := congrArg (fun x : MonoidAlgebra R (Equiv.Perm (Fin d)) => x.coeff 1) heq
  simp [a, MonoidAlgebra.coeff_sum, sum_apply, Finsupp.single_apply,
    show (1 : ℤˣ) ≠ -1 by decide] at hone

/-- **The faithfulness threshold.**  Over a nontrivial commutative semiring, the algebra map
`R[S_d] → End((Rⁿ)^{⊗d})` is injective exactly when the tensor degree does not exceed the
dimension. -/
theorem permTensorActionAlgHom_injective_iff [Nontrivial R] :
    Function.Injective (permTensorActionAlgHom R n d) ↔ d ≤ n :=
  ⟨fun hinj => not_lt.mp fun h => permTensorActionAlgHom_not_injective_of_lt h hinj,
    permTensorActionAlgHom_injective_of_le⟩

end CommSemiring

section CommRing

variable (R : Type u) (n d : ℕ) [CommRing R]

variable {R n d}

/-- **Signed sums over many transpositions die below the threshold.**  Let `H` be a subgroup of
`S_d` containing every transposition of a set `X` of more than `n` tensor places.  Then the signed
sum `∑_{σ ∈ H} sgn(σ) σ` annihilates `(Rⁿ)^{⊗d}` over every commutative ring. -/
theorem permTensorActionAlgHom_subgroupCharSum_sign_eq_zero {H : Subgroup (Equiv.Perm (Fin d))}
    [Fintype H] {X : Finset (Fin d)} (hX : n < X.card)
    (hH : ∀ i ∈ X, ∀ j ∈ X, Equiv.swap i j ∈ H) :
    permTensorActionAlgHom R n d
        (subgroupCharSum ((Units.coeHom R).comp (signLinearCharacter R (Fin d))) H) = 0 := by
  classical
  refine (tensorPowerBasis R n d).ext fun f => ?_
  obtain ⟨i, hi, j, hj, hij, hfix⟩ := exists_swap_fixing_tensorPowerBasis R f hX
  rw [LinearMap.zero_apply, permTensorActionAlgHom_def]
  exact asAlgebraHom_subgroupCharSum_apply_eq_zero_of_orderOf_eq_two _ _ _ (hH i hi j hj)
    (Equiv.Perm.IsSwap.orderOf ⟨i, j, hij, rfl⟩) (by simp [signLinearCharacter_swap hij]) hfix

/-- **The antisymmetrizer dies below the threshold.**  If the dimension is smaller than the tensor
degree, then every monomial basis vector of `(Rⁿ)^{⊗d}` repeats a factor, and the full
antisymmetrizer `∑_σ sgn(σ) σ` annihilates the whole tensor power. -/
theorem permTensorActionAlgHom_sum_sign_eq_zero (h : n < d) :
    permTensorActionAlgHom R n d
        (∑ σ : Equiv.Perm (Fin d), MonoidAlgebra.single σ ((Equiv.Perm.sign σ : ℤ) : R)) = 0 := by
  classical
  have htop := subgroupCharSum_eq_sum_of_eq_top
    ((Units.coeHom R).comp (signLinearCharacter R (Fin d))) (⊤ : Subgroup (Equiv.Perm (Fin d))) rfl
  simp only [MonoidHom.coe_comp, Function.comp_apply, Units.coeHom_apply,
    coe_signLinearCharacter_apply, MonoidAlgebra.of_apply, MonoidAlgebra.smul_single,
    smul_eq_mul, mul_one] at htop
  rw [← htop]
  exact permTensorActionAlgHom_subgroupCharSum_sign_eq_zero (X := Finset.univ) (by simpa using h)
    fun _ _ _ _ => Subgroup.mem_top _

end CommRing

section CommSemiring

variable (R : Type u) (n d : ℕ) [CommSemiring R]

variable {R n d}

/-- With at most one coordinate direction the tensor slots cannot be told apart, and the
permutation action on `(Rⁿ)^{⊗d}` is trivial. -/
theorem permTensorAction_eq_one_of_le_one (h : n ≤ 1) (σ : Equiv.Perm (Fin d)) :
    permTensorAction R n d σ = 1 := by
  have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr h
  refine (tensorPowerBasis R n d).ext fun f => ?_
  rw [permTensorAction_tensorPowerBasis, one_apply_eq_self]
  exact congrArg _ (funext fun i => Subsingleton.elim _ _)

/-- With at least two coordinate directions the permutation action on `(Rⁿ)^{⊗d}` is faithful:
the monomial basis vector marking a single tensor slot already detects the permutation. -/
theorem permTensorAction_injective_of_two_le [Nontrivial R] (h : 2 ≤ n) :
    Function.Injective (permTensorAction R n d) := by
  classical
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr h
  obtain ⟨a, b, hab⟩ := exists_pair_ne (Fin n)
  intro σ τ hστ
  have hsymm : σ.symm = τ.symm := by
    refine Equiv.ext fun x => ?_
    have himg : permTensorAction R n d σ
          (tensorPowerBasis R n d fun y => if y = σ.symm x then a else b) =
        permTensorAction R n d τ
          (tensorPowerBasis R n d fun y => if y = σ.symm x then a else b) := by
      rw [hστ]
    rw [permTensorAction_tensorPowerBasis, permTensorAction_tensorPowerBasis] at himg
    have hfun := congrFun ((tensorPowerBasis R n d).injective himg) x
    rw [ite_eq_left rfl] at hfun
    by_contra hne
    rw [ite_eq_right fun hc => hne hc.symm] at hfun
    exact hab hfun
  simpa using congrArg Equiv.symm hsymm

/-- **When the permutation representation itself is faithful.**  Unlike the group-algebra image,
the representation of `S_d` on `(Rⁿ)^{⊗d}` is faithful for every tensor degree once `2 ≤ n`; it
fails only when the dimension collapses the action while there is more than one slot to permute. -/
theorem permTensorAction_injective_iff [Nontrivial R] :
    Function.Injective (permTensorAction R n d) ↔ 2 ≤ n ∨ d ≤ 1 := by
  refine ⟨fun hinj => ?_, ?_⟩
  · rcases le_or_gt 2 n with h2 | h2
    · exact Or.inl h2
    refine Or.inr ?_
    by_contra hd
    have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr (by omega)
    obtain ⟨a, b, hab⟩ := exists_pair_ne (Fin d)
    have hswap : Equiv.swap a b = 1 :=
      hinj (by rw [permTensorAction_eq_one_of_le_one (by omega), map_one])
    rw [Equiv.Perm.one_def, Equiv.swap_eq_refl_iff] at hswap
    exact hab hswap
  · rintro (h | h)
    · exact permTensorAction_injective_of_two_le h
    · have : Subsingleton (Fin d) := Fin.subsingleton_iff_le_one.mpr h
      exact fun σ τ _ => Equiv.ext fun x => Subsingleton.elim _ _

end CommSemiring

end TauCeti
