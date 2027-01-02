/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.NoncommSymmetricFunction.Elementary
import TauCeti.Combinatorics.Enumerative.Composition.Refinement

/-!
# The ribbon basis of the noncommutative symmetric functions

Over a commutative ring `R`, the **ribbon function** of a composition `α` of `n` is the signed sum

`R_α = ∑_β (-1)^(ℓ(α) - ℓ(β)) H_β`

over the compositions `β` of `n` that `α` refines, that is, whose boundaries are among those of
`α`. For instance `R_(n) = H_n` and `R_(1,1) = H₁ H₁ - H₂`. The signs are the Möbius function of
the refinement order, which through the boundaries is the Boolean lattice of subsets of
`{1, …, n - 1}`; so the relation inverts to `H_α = ∑_β R_β`, over the same `β`, and the `R_α`
form a basis of `NSym`, the **ribbon basis**.

The ribbon functions multiply by the rule

`R_α R_β = R_(α · β) + R_(α ⊙ β)`

for nonempty `α` and `β`, where `α · β` is the concatenation and `α ⊙ β` the near-concatenation,
which adds the last part of `α` to the first part of `β`. The coarsenings of `α · β` are the
`γ · δ` and the `γ ⊙ δ`, with `γ` coarser than `α` and `δ` coarser than `β`
(`Composition.sum_boundaries_subset_append`), and the coarsenings of `α ⊙ β` are the `γ ⊙ δ`
(`Composition.sum_boundaries_subset_nearAppend`); comparing the signs gives the rule.

The two extreme compositions give the two families of generators: `R_(n) = H_n` for `n ≥ 1`, and
the ribbon function of `(1, …, 1)`, which every composition of `n` is coarser than, is the
noncommutative elementary symmetric function `E_n`. In degree zero the second equality is
`R_∅ = E₀ = 1`. For `n ≥ 1` it follows from the product rule: the sum
`∑_{i < n} (-1)^i R_(1^i) H_(n - i)` telescopes to `(-1)^(n - 1) R_(1^n)`, which is the recursion
`TauCeti.NoncommSymmetricFunction.esymm_eq_neg_sum` for the `E_n`.

As mathematical background, not formalized here: under the projection of `NSym` onto the
symmetric functions, `R_α` maps to the skew Schur function of the ribbon diagram of `α`, which is
where the name comes from. The pairing of `NSym` with the quasisymmetric functions, for which the
ribbon basis is dual to the fundamental quasisymmetric functions, is in
`TauCeti.RingTheory.NoncommSymmetricFunction.Pairing`.

## Main definitions

* `TauCeti.NoncommSymmetricFunction.ribbon R α`: the ribbon function `R_α`.
* `TauCeti.NoncommSymmetricFunction.basisRibbon R`: the ribbon basis of `NSym`, indexed by the
  compositions of all sizes.

## Main results

* `TauCeti.NoncommSymmetricFunction.hsymmComposition_eq_sum_ribbon`: `H_α = ∑_β R_β` over the `β`
  that `α` refines.
* `TauCeti.NoncommSymmetricFunction.basisRibbon_apply`: the basis vector of the ribbon basis at
  `α` is `R_α`.
* `TauCeti.NoncommSymmetricFunction.ribbon_mul_ribbon`: `R_α R_β = R_(α · β) + R_(α ⊙ β)` for
  nonempty `α` and `β`.
* `TauCeti.NoncommSymmetricFunction.ribbon_of_composition_zero`,
  `TauCeti.NoncommSymmetricFunction.ribbon_single`,
  `TauCeti.NoncommSymmetricFunction.ribbon_ones`: `R_∅ = 1`, `R_(n) = H_n` and
  `R_(1, …, 1) = E_n`.
* `TauCeti.NoncommSymmetricFunction.esymm_eq_sum_hsymmComposition`:
  `E_n = ∑_α (-1)^(n - ℓ(α)) H_α`, over all compositions `α` of `n`.
* `TauCeti.NoncommSymmetricFunction.basisRibbon_repr_esymm`,
  `TauCeti.NoncommSymmetricFunction.basisHsymm_repr_esymm`: the coordinates of `E_n` in the ribbon
  basis and in the basis `H_α`.

## References

* I. M. Gelfand, D. Krob, A. Lascoux, B. Leclerc, V. S. Retakh and J.-Y. Thibon,
  *Noncommutative symmetric functions*, Adv. Math. 112 (1995), 218–348, §3.2: the ribbon
  Schur functions and their product.
* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, arXiv:1409.8356, §5.4.
-/

public section

namespace TauCeti

namespace NoncommSymmetricFunction

variable (R : Type*) [CommRing R]

/-- The **ribbon function** `R_α = ∑_β (-1)^(ℓ(α) - ℓ(β)) H_β` of a composition `α`, the sum over
the compositions `β` of `n` that `α` refines, that is, whose boundaries are among those of `α`. -/
def ribbon {n : ℕ} (α : Composition n) : NoncommSymmetricFunction R :=
  ∑ β : Composition n with β.boundaries ⊆ α.boundaries,
    (-1 : R) ^ (α.length - β.length) • hsymmComposition R β

/-- `R_α` is the signed sum of the `H_β` over the compositions `β` that `α` refines. -/
theorem ribbon_def {n : ℕ} (α : Composition n) :
    ribbon R α = ∑ β : Composition n with β.boundaries ⊆ α.boundaries,
      (-1 : R) ^ (α.length - β.length) • hsymmComposition R β := (rfl)

/-- `R_α` lies in degree `n` for `α` a composition of `n`. -/
@[simp]
theorem ribbon_mem_homogeneousSubmodule {n : ℕ} (α : Composition n) :
    ribbon R α ∈ homogeneousSubmodule R n :=
  Submodule.sum_mem _ fun β _ => Submodule.smul_mem _ _
    (hsymmComposition_mem_homogeneousSubmodule R β)

/-- **The complete products in the ribbon basis**: `H_α = ∑_β R_β`, the sum over the compositions
`β` that `α` refines. -/
theorem hsymmComposition_eq_sum_ribbon {n : ℕ} (α : Composition n) :
    hsymmComposition R α = ∑ β : Composition n with β.boundaries ⊆ α.boundaries, ribbon R β :=
  Composition.forall_eq_sum_boundaries_subset_iff.2
    (fun β => by
      simp only [ribbon_def, ← Int.cast_smul_eq_zsmul R, Int.cast_pow, Int.cast_neg, Int.cast_one])
    α

/-- The ribbon functions are the image of the basis `H_α` under the linear map `H_α ↦ R_α`. -/
private noncomputable def toRibbon : NoncommSymmetricFunction R →ₗ[R] NoncommSymmetricFunction R :=
  (basisHsymm R).constr R fun α => ribbon R α.2

/-- The inverse of `toRibbon`: `H_α ↦ ∑_β H_β`, over the `β` that `α` refines. -/
private noncomputable def ofRibbon : NoncommSymmetricFunction R →ₗ[R] NoncommSymmetricFunction R :=
  (basisHsymm R).constr R fun α =>
    ∑ β : Composition α.1 with β.boundaries ⊆ α.2.boundaries, hsymmComposition R β

private theorem toRibbon_hsymmComposition {n : ℕ} (α : Composition n) :
    toRibbon R (hsymmComposition R α) = ribbon R α := by
  rw [← basisHsymm_apply R ⟨n, α⟩, toRibbon, Module.Basis.constr_basis]

private theorem ofRibbon_hsymmComposition {n : ℕ} (α : Composition n) :
    ofRibbon R (hsymmComposition R α) =
      ∑ β : Composition n with β.boundaries ⊆ α.boundaries, hsymmComposition R β := by
  rw [← basisHsymm_apply R ⟨n, α⟩, ofRibbon, Module.Basis.constr_basis]

private theorem toRibbon_comp_ofRibbon : toRibbon R ∘ₗ ofRibbon R = LinearMap.id := by
  refine (basisHsymm R).ext fun α => ?_
  rw [LinearMap.comp_apply, basisHsymm_apply, ofRibbon_hsymmComposition, map_sum,
    LinearMap.id_apply, hsymmComposition_eq_sum_ribbon]
  exact Finset.sum_congr rfl fun β _ => toRibbon_hsymmComposition R β

private theorem ofRibbon_comp_toRibbon : ofRibbon R ∘ₗ toRibbon R = LinearMap.id := by
  refine (basisHsymm R).ext fun α => ?_
  rw [LinearMap.comp_apply, basisHsymm_apply, toRibbon_hsymmComposition, LinearMap.id_apply,
    ribbon_def, map_sum, (Composition.forall_eq_sum_boundaries_subset_iff
      (g := hsymmComposition R)).1 (fun _ => rfl) α.2]
  simp only [map_smul, ofRibbon_hsymmComposition, ← Int.cast_smul_eq_zsmul R, Int.cast_pow,
    Int.cast_neg, Int.cast_one]

/-- **The ribbon basis** `R_α` of `NSym`, indexed by the compositions of all sizes. -/
noncomputable def basisRibbon :
    Module.Basis (Σ n, Composition n) R (NoncommSymmetricFunction R) :=
  (basisHsymm R).map
    (LinearEquiv.ofLinearMap (toRibbon R) (ofRibbon R) (toRibbon_comp_ofRibbon R)
      (ofRibbon_comp_toRibbon R))

/-- **The basis vector of `TauCeti.NoncommSymmetricFunction.basisRibbon` at `α` is `R_α`.** -/
@[simp]
theorem basisRibbon_apply (α : Σ n, Composition n) : basisRibbon R α = ribbon R α.2 := by
  rw [basisRibbon, Module.Basis.map_apply, LinearEquiv.coe_ofLinearMap, basisHsymm_apply,
    toRibbon_hsymmComposition]

/-- **The ribbon coordinates of a ribbon function**: `R_α` is the basis vector of index `α`. -/
@[simp]
theorem basisRibbon_repr_ribbon {n : ℕ} (α : Composition n) :
    (basisRibbon R).repr (ribbon R α) = Finsupp.single ⟨n, α⟩ 1 := by
  rw [← basisRibbon_apply R ⟨n, α⟩, Module.Basis.repr_self]

/-- **The ribbon coordinates of a complete product**: the coordinate of `H_α` at `R_β` is `1` if
`α` refines `β` and `0` otherwise. -/
@[simp]
theorem basisRibbon_repr_hsymmComposition {n : ℕ} (α β : Composition n) :
    (basisRibbon R).repr (hsymmComposition R α) ⟨n, β⟩ =
      if β.boundaries ⊆ α.boundaries then 1 else 0 := by
  classical
  simp [hsymmComposition_eq_sum_ribbon, Finsupp.single_apply]

/-- **The coordinates of a ribbon function in the basis `H_α`**: the coordinate of `R_α` at `H_β` is
`(-1)^(ℓ(α) - ℓ(β))` if `α` refines `β` and `0` otherwise. -/
@[simp]
theorem basisHsymm_repr_ribbon {n : ℕ} (α β : Composition n) :
    (basisHsymm R).repr (ribbon R α) ⟨n, β⟩ =
      if β.boundaries ⊆ α.boundaries then (-1) ^ (α.length - β.length) else 0 := by
  classical
  simp [ribbon_def, Finsupp.single_apply]

/-- **The ribbon function of a single part** is the complete homogeneous function:
`R_(n) = H_n`. -/
@[simp]
theorem ribbon_single {n : ℕ} (h : 0 < n) : ribbon R (Composition.single n h) = hsymm R n := by
  rw [ribbon_def, Finset.sum_eq_single_of_mem (Composition.single n h) (by simp),
    Nat.sub_self, pow_zero, one_smul, hsymmComposition_single]
  intro β hβ hne
  refine absurd ((Composition.eq_single_iff_length h).2 ?_) hne
  have h₁ := Composition.length_le_length_of_boundaries_subset (Finset.mem_filter.1 hβ).2
  have h₂ := β.length_pos_of_pos h
  rw [Composition.single_length] at h₁
  omega

/-- **The ribbon function of the empty composition** is `1`: `R_∅ = H_∅ = 1`. -/
@[simp]
theorem ribbon_of_composition_zero (α : Composition 0) : ribbon R α = 1 := by
  have hα : α ∈ Finset.univ.filter fun β : Composition 0 => β.boundaries ⊆ α.boundaries :=
    Finset.mem_filter.2 ⟨Finset.mem_univ α, Finset.Subset.refl _⟩
  rw [ribbon_def, Finset.sum_eq_single_of_mem α hα fun β _ hβ => absurd (Subsingleton.elim β α) hβ,
    Nat.sub_self, pow_zero, one_smul, hsymmComposition_def, α.blocks_eq_nil.2 rfl]
  simp

/-- **The ribbon function depends only on the list of parts**: compositions with the same parts
have the same ribbon function, also when they are given as compositions of different expressions
for their size. -/
theorem ribbon_eq_of_blocks_eq {m n : ℕ} {α : Composition m} {β : Composition n}
    (h : α.blocks = β.blocks) : ribbon R α = ribbon R β :=
  congrArg (fun x : Σ n, Composition n => ribbon R x.2)
    (Composition.sigma_eq_iff_blocks_eq (c := ⟨m, α⟩) (c' := ⟨n, β⟩) |>.2 h)

/-- **The product rule of the ribbon functions**: for nonempty compositions `α` and `β`,
`R_α R_β = R_(α · β) + R_(α ⊙ β)`, with `α · β` the concatenation and `α ⊙ β` the
near-concatenation, which adds the last part of `α` to the first part of `β`. -/
theorem ribbon_mul_ribbon {m n : ℕ} (α : Composition m) (β : Composition n) (hm : m ≠ 0)
    (hn : n ≠ 0) :
    ribbon R α * ribbon R β = ribbon R (α.append β) + ribbon R (α.nearAppend β) := by
  rw [ribbon_def, ribbon_def, Finset.sum_mul_sum, ribbon_def, ribbon_def,
    Composition.sum_boundaries_subset_append α β hm hn,
    Composition.sum_boundaries_subset_nearAppend α β hm hn, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun γ hγ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun δ hδ => ?_
  have hγα := Composition.length_le_length_of_boundaries_subset (Finset.mem_filter.1 hγ).2
  have hδβ := Composition.length_le_length_of_boundaries_subset (Finset.mem_filter.1 hδ).2
  have hγ₀ := γ.length_pos_of_pos (Nat.pos_of_ne_zero hm)
  have hδ₀ := δ.length_pos_of_pos (Nat.pos_of_ne_zero hn)
  -- The three signs are `ε`, `-ε` and `ε` for `ε = (-1)^(ℓ(α) - ℓ(γ)) (-1)^(ℓ(β) - ℓ(δ))`.
  have h₁ : α.length + β.length - (γ.length + δ.length) =
      α.length - γ.length + (β.length - δ.length) := by omega
  have h₂ : α.length + β.length - (γ.length + δ.length - 1) =
      α.length - γ.length + (β.length - δ.length) + 1 := by omega
  have h₃ : α.length + β.length - 1 - (γ.length + δ.length - 1) =
      α.length - γ.length + (β.length - δ.length) := by omega
  rw [smul_mul_smul_comm, ← hsymmComposition_append, Composition.length_append,
    Composition.length_append, Composition.length_nearAppend _ _ hm hn,
    Composition.length_nearAppend _ _ hm hn, ← pow_add, h₁, h₂, h₃, pow_succ, mul_neg_one,
    neg_smul, add_assoc, neg_add_cancel, add_zero]

/-- **The case `β = (b)` of the product rule**: if the parts of `α` are those of a nonempty
composition `β` followed by `b`, then `R_α = R_β H_b - R_(β ⊙ (b))`. -/
theorem ribbon_eq_ribbon_mul_hsymm_sub {m n : ℕ} {α : Composition m} (β : Composition n)
    (hn : n ≠ 0) {b : ℕ} (hb : 0 < b) (hα : α.blocks = β.blocks ++ [b]) :
    ribbon R α =
      ribbon R β * hsymm R b - ribbon R (β.nearAppend (Composition.single b hb)) := by
  rw [ribbon_eq_of_blocks_eq R (β := β.append (Composition.single b hb)) (by simp [hα]),
    ← ribbon_single R hb]
  exact eq_sub_of_add_eq (ribbon_mul_ribbon R β _ hn hb.ne').symm

/-- The ribbon function of `(1, …, 1, b)`, with `k` parts `1` before the last part `b`, is the
alternating sum `∑_{i ≤ k} (-1)^(k + i) R_(1^i) H_(k + b - i)`: by the product rule, consecutive
terms share a ribbon function, with opposite signs. -/
private theorem ribbon_eq_sum_ribbon_ones_mul_hsymm {k m b : ℕ} {α : Composition m} (hb : 0 < b)
    (hα : α.blocks = List.replicate k 1 ++ [b]) :
    ribbon R α = ∑ i ∈ Finset.range (k + 1),
      (-1) ^ (k + i) * ribbon R (Composition.ones i) * hsymm R (k + b - i) := by
  induction k generalizing m b with
  | zero => simp [ribbon_eq_of_blocks_eq R (β := Composition.single b hb) (by simpa using hα)]
  | succ k ih =>
    have hones : Composition.ones (k + 1) =
        (Composition.ones k).append (Composition.single 1 one_pos) :=
      Composition.ext (by simp [List.replicate_succ'])
    have hnear : ((Composition.ones (k + 1)).nearAppend (Composition.single b hb)).blocks =
        List.replicate k 1 ++ [1 + b] := by
      rw [hones, Composition.append_single_nearAppend_single_blocks _ one_pos hb,
        Composition.ones_blocks]
    rw [ribbon_eq_ribbon_mul_hsymm_sub R (Composition.ones (k + 1)) k.succ_ne_zero hb
        (by simp [hα]),
      ih (by omega) hnear, Finset.sum_range_succ _ (k + 1), Nat.add_sub_cancel_left,
      Even.neg_one_pow ⟨k + 1, rfl⟩, one_mul, sub_eq_neg_add, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_right_comm k 1 i, pow_succ, add_assoc k 1 b]
    simp

/-- **The ribbon function of `(1, …, 1)`** is the noncommutative elementary symmetric function:
`R_(1, …, 1) = E_n`. -/
@[simp]
theorem ribbon_ones (n : ℕ) : ribbon R (Composition.ones n) = esymm R n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain _ | k := n
    · simp
    rw [ribbon_eq_sum_ribbon_ones_mul_hsymm R (k := k) one_pos (by simp [List.replicate_succ']),
      esymm_eq_neg_sum R k.succ_ne_zero, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [ih i (Finset.mem_range.1 hi), add_right_comm k 1 i, pow_succ]
    simp

/-- **The expansion of `E_n` in the basis `H_α`**: `E_n = ∑_α (-1)^(n - ℓ(α)) H_α`, the sum over
all compositions `α` of `n`. -/
theorem esymm_eq_sum_hsymmComposition (n : ℕ) :
    esymm R n = ∑ α : Composition n, (-1 : R) ^ (n - α.length) • hsymmComposition R α := by
  simp [← ribbon_ones, ribbon_def]

/-- **The ribbon coordinates of `E_n`**: `E_n = R_(1, …, 1)` is the basis vector of index
`(1, …, 1)`. -/
@[simp]
theorem basisRibbon_repr_esymm (n : ℕ) :
    (basisRibbon R).repr (esymm R n) = Finsupp.single ⟨n, Composition.ones n⟩ 1 := by
  rw [← ribbon_ones, basisRibbon_repr_ribbon]

/-- **The coordinates of `E_n` in the basis `H_α`**: the coordinate at `H_α` is
`(-1)^(n - ℓ(α))`, for every composition `α` of `n`. -/
@[simp]
theorem basisHsymm_repr_esymm {n : ℕ} (α : Composition n) :
    (basisHsymm R).repr (esymm R n) ⟨n, α⟩ = (-1) ^ (n - α.length) := by
  rw [← ribbon_ones, basisHsymm_repr_ribbon]
  simp

end NoncommSymmetricFunction

end TauCeti
