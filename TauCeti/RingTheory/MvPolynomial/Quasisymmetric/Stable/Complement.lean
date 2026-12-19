/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Composition.Complement
public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Stable.Shuffle
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Omega
import Mathlib.LinearAlgebra.Basis.Bilinear

/-!
# The complementation involution of the quasisymmetric functions

Over a commutative ring `R`, the fundamental quasisymmetric functions `F_α` form a basis of the
ring `QSym_R` of quasisymmetric functions. The **complementation** `κ` is the linear automorphism of
`QSym_R` sending `F_α` to `F_(αᶜ)`, where `αᶜ` is the complement of the composition `α`
(`Composition.complement`): the composition whose interior boundaries are the interior points that
are not boundaries of `α`. For instance `κ(F_(2,1)) = F_(1,2)`, and `κ(F_(n)) = F_(1, …, 1)` for
`n > 0`. It preserves the degree, and in degree `n` it is the linear automorphism
`TauCeti.stableQuasisymmetricComplement R n`.

The complementation is an involutive algebra automorphism
`TauCeti.QuasisymmetricFunction.complement R` of `QSym_R`, and it restricts to the involution `ω`
on the symmetric functions, along the inclusion `ι : Λ_R → QSym_R`. Unlike the reversal `ρ`
(`TauCeti.QuasisymmetricFunction.reverse`), which reverses the order of the variables in every
finite alphabet and fixes the symmetric functions, `κ` is defined on the fundamental basis, and it
does not fix the symmetric functions: `κ(ι h_2) = ι e_2`.

## Main definitions

* `TauCeti.stableQuasisymmetricComplement R n`: the complementation of the quasisymmetric functions
  of degree `n`, as a linear automorphism.
* `TauCeti.QuasisymmetricFunction.complement R`: the complementation `κ` of the ring of
  quasisymmetric functions, as an algebra automorphism.

## Main results

* `TauCeti.stableQuasisymmetricComplement_stableFundamentalQuasisymmetric`: `κ(F_α) = F_(αᶜ)`.
* `TauCeti.QuasisymmetricFunction.complement_complement`: `κ` is an involution.
* `TauCeti.QuasisymmetricFunction.complement_toQuasisymmetricFunction`: `κ` restricts to `ω` on the
  symmetric functions, `κ (ι f) = ι (ω f)`.

## Implementation notes

Multiplicativity comes from the product rule for the `F_α` over shuffles, in
`TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Stable.Shuffle`: `F_α F_β` is the sum of the
`F_(comp w)` over the shuffles `w` of two words `u` and `v` with distinct letters and descent
compositions `α` and `β`. Reversing the order of the letters of an injective word complements its
descent composition (`Composition.ofDescentSet_descentSet_toDual_comp`), and reversing the order of
the letters of `u` and `v` reverses it in each of their shuffles, so `F_(αᶜ) F_(βᶜ)` is the sum of
the `F_((comp w)ᶜ)`.

## References

* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, Proposition 5.2.15, formula
  (5.2.6): the product rule for the `F_α` as a sum over shuffles.
* K. Luoto, S. Mykytiuk and S. van Willigenburg, *An Introduction to Quasisymmetric Schur
  Functions*, §3.6, where the complementation is one of the automorphisms of `QSym`.
-/

public section

namespace TauCeti

open Function

section Degree

variable (R : Type*) [CommRing R] (n : ℕ)

/-- **The complementation of the quasisymmetric functions of degree `n`**: the linear automorphism
sending each fundamental quasisymmetric function `F_α` to `F_(αᶜ)`
(`TauCeti.stableQuasisymmetricComplement_stableFundamentalQuasisymmetric`). It is its own inverse
(`TauCeti.stableQuasisymmetricComplement_symm`). -/
noncomputable def stableQuasisymmetricComplement :
    stableQuasisymmetricSubmodule R n ≃ₗ[R] stableQuasisymmetricSubmodule R n :=
  (stableFundamentalQuasisymmetricBasis R n).equiv (stableFundamentalQuasisymmetricBasis R n)
    (Composition.complement_involutive.toPerm _)

variable {R n}

/-- **The complementation sends `F_α` to `F_(αᶜ)`**, for the complement `αᶜ` of the composition
`α`. -/
@[simp]
theorem stableQuasisymmetricComplement_stableFundamentalQuasisymmetric (α : Composition n) :
    stableQuasisymmetricComplement R n (stableFundamentalQuasisymmetric R α) =
      stableFundamentalQuasisymmetric R α.complement := by
  rw [← stableFundamentalQuasisymmetricBasis_apply, stableQuasisymmetricComplement,
    Module.Basis.equiv_apply, Involutive.coe_toPerm, stableFundamentalQuasisymmetricBasis_apply]

/-- **The fundamental coordinates of a complementation**: the coordinate of `κ f` at `F_α` is the
coordinate of `f` at `F_(αᶜ)`. -/
@[simp]
theorem stableFundamentalQuasisymmetricBasis_repr_stableQuasisymmetricComplement
    (f : stableQuasisymmetricSubmodule R n) (α : Composition n) :
    (stableFundamentalQuasisymmetricBasis R n).repr (stableQuasisymmetricComplement R n f) α =
      (stableFundamentalQuasisymmetricBasis R n).repr f α.complement := by
  -- Mapping the fundamental basis along `κ` permutes it by the complement.
  have h := congrArg (fun b => b.repr (stableQuasisymmetricComplement R n f) α.complement)
    ((stableFundamentalQuasisymmetricBasis R n).map_equiv (stableFundamentalQuasisymmetricBasis R n)
      (Composition.complement_involutive.toPerm _))
  simp only [← stableQuasisymmetricComplement.eq_1, Module.Basis.map_repr, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply, Module.Basis.repr_reindex_apply, Equiv.symm_symm,
    Involutive.coe_toPerm, Composition.complement_complement] at h
  exact h.symm

/-- The complementation of the quasisymmetric functions of degree `n` is an involution. -/
@[simp]
theorem stableQuasisymmetricComplement_stableQuasisymmetricComplement
    (f : stableQuasisymmetricSubmodule R n) :
    stableQuasisymmetricComplement R n (stableQuasisymmetricComplement R n f) = f :=
  (stableFundamentalQuasisymmetricBasis R n).ext_elem fun α => by simp

variable (R n) in
/-- The complementation of the quasisymmetric functions of degree `n` is its own inverse. -/
@[simp]
theorem stableQuasisymmetricComplement_symm :
    (stableQuasisymmetricComplement R n).symm = stableQuasisymmetricComplement R n :=
  LinearEquiv.ext fun f => (LinearEquiv.symm_apply_eq _).mpr
    (stableQuasisymmetricComplement_stableQuasisymmetricComplement f).symm

end Degree

namespace QuasisymmetricFunction

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The complementation of `QSym_R`, as a linear automorphism acting on each degree. -/
private noncomputable abbrev complementLinearEquiv :
    QuasisymmetricFunction R ≃ₗ[R] QuasisymmetricFunction R :=
  DirectSum.congrLinearEquiv (stableQuasisymmetricComplement R)

private theorem complementLinearEquiv_of (f : stableQuasisymmetricSubmodule R n) :
    complementLinearEquiv (DirectSum.of _ n f) =
      DirectSum.of _ n (stableQuasisymmetricComplement R n f) := by
  rw [complementLinearEquiv, DirectSum.coe_congrLinearEquiv, DirectSum.lmap_of,
    LinearEquiv.coe_toLinearMap]

open Classical in
/-- **The complementation of a product of two fundamental quasisymmetric functions**: for words `u`
and `v` whose letters are all distinct, it is the product of the fundamental quasisymmetric
functions of the descent compositions of `u` and `v` with the order of the letters reversed. -/
private theorem complementLinearEquiv_of_mul_of {L : Type*} [LinearOrder L] {m : ℕ}
    {u : Fin m → L} {v : Fin n → L} (h : Injective (Sum.elim u v)) :
    complementLinearEquiv (R := R)
        (DirectSum.of _ m
            (stableFundamentalQuasisymmetric R (Composition.ofDescentSet m (descentSet u))) *
          DirectSum.of _ n
            (stableFundamentalQuasisymmetric R (Composition.ofDescentSet n (descentSet v)))) =
      DirectSum.of _ m (stableFundamentalQuasisymmetric R
          (Composition.ofDescentSet m (descentSet (OrderDual.toDual ∘ u)))) *
        DirectSum.of _ n (stableFundamentalQuasisymmetric R
          (Composition.ofDescentSet n (descentSet (OrderDual.toDual ∘ v)))) := by
  have hdual : Sum.elim (OrderDual.toDual ∘ u) (OrderDual.toDual ∘ v) =
      OrderDual.toDual ∘ Sum.elim u v :=
    (Sum.comp_elim _ _ _).symm
  rw [of_stableFundamentalQuasisymmetric_mul_of_stableFundamentalQuasisymmetric h,
    of_stableFundamentalQuasisymmetric_mul_of_stableFundamentalQuasisymmetric
      (hdual ▸ OrderDual.toDual.injective.comp h), map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [complementLinearEquiv_of, stableQuasisymmetricComplement_stableFundamentalQuasisymmetric,
    hdual, comp_assoc, Composition.ofDescentSet_descentSet_toDual_comp (h.comp w.val.injective)]

/-- **The complementation is multiplicative on the fundamental quasisymmetric functions**:
`κ(F_α F_β) = F_(αᶜ) F_(βᶜ)`. -/
private theorem complementLinearEquiv_of_stableFundamentalQuasisymmetric_mul {m : ℕ}
    (α : Composition m) (β : Composition n) :
    complementLinearEquiv (R := R)
        (DirectSum.of _ m (stableFundamentalQuasisymmetric R α) *
          DirectSum.of _ n (stableFundamentalQuasisymmetric R β)) =
      DirectSum.of _ m (stableFundamentalQuasisymmetric R α.complement) *
        DirectSum.of _ n (stableFundamentalQuasisymmetric R β.complement) := by
  -- Realize `α` and `β` as the descent compositions of the permutations `u` and `v`, and shift
  -- the letters of `v` past those of `u` so that the letters of the two words are distinct.
  obtain ⟨u, rfl⟩ := Composition.exists_perm_ofDescentSet_descentSet_eq α
  obtain ⟨v, rfl⟩ := Composition.exists_perm_ofDescentSet_descentSet_eq β
  have hu := (Fin.castAdd_injective m n).comp u.injective
  have hv := (Fin.natAdd_injective n m).comp v.injective
  have hinj : Injective (Sum.elim (Fin.castAdd n ∘ u) (Fin.natAdd m ∘ v)) :=
    hu.sumElim hv fun a b hab => by
        have := congrArg Fin.val hab
        simp only [comp_apply, Fin.val_castAdd, Fin.val_natAdd] at this
        omega
  have key := complementLinearEquiv_of_mul_of (R := R) hinj
  rwa [Composition.ofDescentSet_descentSet_toDual_comp hu,
    Composition.ofDescentSet_descentSet_toDual_comp hv,
    (Fin.strictMono_castAdd n).descentSet_comp, (Fin.strictMono_natAdd m).descentSet_comp] at key

/-- **The complementation of `QSym_R` is multiplicative**, as it is on the fundamental basis. -/
private theorem complementLinearEquiv_mul (x y : QuasisymmetricFunction R) :
    complementLinearEquiv (x * y) = complementLinearEquiv x * complementLinearEquiv y := by
  -- Instance synthesis does not find these two instances for `QSym_R` by itself (although it finds
  -- `Algebra R (QuasisymmetricFunction R)`); `LinearMap.mul` needs them.
  have : SMulCommClass R (QuasisymmetricFunction R) (QuasisymmetricFunction R) :=
    Algebra.to_smulCommClass (A := QuasisymmetricFunction R)
  have : IsScalarTower R (QuasisymmetricFunction R) (QuasisymmetricFunction R) :=
    IsScalarTower.right (A := QuasisymmetricFunction R)
  refine LinearMap.congr_fun₂
    (f := (LinearMap.mul R (QuasisymmetricFunction R)).compr₂ complementLinearEquiv.toLinearMap)
    (g := (LinearMap.mul R (QuasisymmetricFunction R)).compl₁₂ complementLinearEquiv.toLinearMap
      complementLinearEquiv.toLinearMap)
    (LinearMap.ext_basis (fundamentalBasis R) (fundamentalBasis R) fun α β => ?_) x y
  simp only [LinearMap.compl₁₂_apply, LinearMap.compr₂_apply, LinearMap.mul_apply',
    LinearEquiv.coe_toLinearMap, fundamentalBasis_apply,
    complementLinearEquiv_of_stableFundamentalQuasisymmetric_mul, complementLinearEquiv_of,
    stableQuasisymmetricComplement_stableFundamentalQuasisymmetric]

variable (R) in
/-- **The complementation `κ` of the ring of quasisymmetric functions**: over a commutative ring,
the algebra automorphism of `QSym_R` sending each fundamental quasisymmetric function `F_α` to
`F_(αᶜ)` (`TauCeti.QuasisymmetricFunction.complement_of` and
`TauCeti.stableQuasisymmetricComplement_stableFundamentalQuasisymmetric`). It is its own inverse
(`TauCeti.QuasisymmetricFunction.complement_symm`). -/
noncomputable def complement : QuasisymmetricFunction R ≃ₐ[R] QuasisymmetricFunction R :=
  .ofLinearEquiv complementLinearEquiv complementLinearEquiv_mul

/-- `κ` acts on each degree by `TauCeti.stableQuasisymmetricComplement`. -/
@[simp]
theorem complement_apply (x : QuasisymmetricFunction R) (n : ℕ) :
    complement R x n = stableQuasisymmetricComplement R n (x n) := by
  rw [complement, AlgEquiv.ofLinearEquiv_apply, DirectSum.coe_congrLinearEquiv,
    DirectSum.lmap_apply, LinearEquiv.coe_toLinearMap]

/-- `κ` sends a quasisymmetric function of degree `n` to its complementation in degree `n`. -/
@[simp]
theorem complement_of (f : stableQuasisymmetricSubmodule R n) :
    complement R (DirectSum.of _ n f) =
      DirectSum.of _ n (stableQuasisymmetricComplement R n f) := by
  rw [complement, AlgEquiv.ofLinearEquiv_apply, complementLinearEquiv_of]

/-- **`κ` is an involution.** -/
@[simp]
theorem complement_complement (x : QuasisymmetricFunction R) : complement R (complement R x) = x :=
  DirectSum.ext fun n => by simp

variable (R) in
/-- `κ` is its own inverse. -/
@[simp]
theorem complement_symm : (complement R).symm = complement R :=
  AlgEquiv.ext fun x => (AlgEquiv.symm_apply_eq _).mpr (complement_complement x).symm

/-- **`κ` restricts to `ω` on the symmetric functions**: `κ (ι f) = ι (ω f)` for the inclusion
`ι : Λ_R → QSym_R`. -/
@[simp]
theorem complement_toQuasisymmetricFunction (f : SymmetricFunction R) :
    complement R (SymmetricFunction.toQuasisymmetricFunction R f) =
      SymmetricFunction.toQuasisymmetricFunction R (SymmetricFunction.omega R f) :=
  -- Both sides are algebra homomorphisms in `f`, and `κ(F_(n)) = F_(1, …, 1)` on `h_n = F_(n)`.
  AlgHom.congr_fun
    (φ₁ := (complement R).toAlgHom.comp (SymmetricFunction.toQuasisymmetricFunction R))
    (φ₂ := (SymmetricFunction.toQuasisymmetricFunction R).comp
      (SymmetricFunction.omega R).toAlgHom)
    (SymmetricFunction.algHom_ext_of_stableHsymm fun n => by simp) f

end QuasisymmetricFunction

end TauCeti
