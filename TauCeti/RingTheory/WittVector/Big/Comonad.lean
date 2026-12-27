/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Big.Full

import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# The comonad structure on the full big Witt vectors

Let `W(R)` be the ring of full big Witt vectors of a commutative ring `R`, with its ghost
components `w_n : W(R) → R` and Frobenius endomorphisms `F_n`. This file constructs the natural
ring homomorphism

`Δ : W(R) → W(W(R))` with `w_n(Δ(x)) = F_n(x)` for every `n ≥ 1`,

and proves that `Δ` and the first ghost component `w_1`, which is the first Witt coordinate, make
`W` a comonad on commutative rings: `w_1 ∘ Δ = id`, `W(w_1) ∘ Δ = id` and
`W(Δ) ∘ Δ = Δ ∘ Δ`. A coalgebra for this comonad is a commutative ring with a `Λ`-structure.

The existence of `Δ` is an instance of Dwork's description of the image of the ghost map, applied
to the ring `W(R)` and the Frobenius endomorphisms `F_p`, which lift the `p`-th power maps modulo
`p`.

## Main definitions

* `TauCeti.BigWittVector.comul`: the comultiplication `Δ : W(R) →+* W(W(R))`.

## Main results

* `TauCeti.BigWittVector.ghostComponent_comul`: `w_n(Δ(x)) = F_n(x)`.
* `TauCeti.BigWittVector.comul_map`: naturality of `Δ`.
* `TauCeti.BigWittVector.comul_teichmuller`: `Δ([r]) = [[r]]`.
* `TauCeti.BigWittVector.coeff_one_comul`: the counit law `w_1 ∘ Δ = id`.
* `TauCeti.BigWittVector.map_ghostComponent_comul`: `W(w_n)(Δ(x)) = F_n(x)`; for `n = 1` this is
  the counit law `W(w_1) ∘ Δ = id`.
* `TauCeti.BigWittVector.map_comul_comul`: coassociativity.

## References

* L. Hesselholt, *The big de Rham–Witt complex*, Acta Math. 214 (2015), §1; Proposition 1.19
  of arXiv:1006.3125v3.
-/

public section

noncomputable section

namespace TauCeti.BigWittVector

open BigWitt _root_.MvPolynomial Function

variable {R R' : Type*} [CommRing R] [CommRing R']

/-- The comultiplication of the universal big Witt vector: Dwork's criterion over the ring
`W(ℤ[X_1, X_2, …])` with its Frobenius endomorphisms. -/
private theorem exists_universalComul :
    ∃ y : BigWittVector ⊤ (BigWittVector ⊤ (MvPolynomial ℕ ℤ)), ∀ n,
      ghostComponent n y = frobeniusEnd n (mk' X) := by
  simpa using exists_ghostComponent_eq (frobeniusEndMonoidHom (MvPolynomial ℕ ℤ))
    (fun p hp x ↦ by simpa using frobeniusEnd_sub_pow_mem_span hp x) (mk' X)

/-- The specialization of the universal big Witt vector at the coordinates of `x`. -/
private def evalCoeff (x : BigWittVector ⊤ R) : MvPolynomial ℕ ℤ →+* R :=
  (aeval x.coeff : MvPolynomial ℕ ℤ →ₐ[ℤ] R).toRingHom

private theorem map_evalCoeff (x : BigWittVector ⊤ R) : map (evalCoeff x) (mk' X) = x := by
  ext k
  by_cases hk : k ∈ (⊤ : TruncationSet)
  · simp [evalCoeff, hk]
  · simp [coeff_eq_zero_of_notMem _ k hk]

private def comulFun (x : BigWittVector ⊤ R) : BigWittVector ⊤ (BigWittVector ⊤ R) :=
  map (map (evalCoeff x)) exists_universalComul.choose

private theorem ghostComponent_comulFun (n : ℕ+) (x : BigWittVector ⊤ R) :
    ghostComponent n (comulFun x) = frobeniusEnd n x := by
  rw [comulFun, ghostComponent_map, exists_universalComul.choose_spec, ← frobeniusEnd_map,
    map_evalCoeff]

private theorem map_comulFun (f : R →+* R') (x : BigWittVector ⊤ R) :
    map (map f) (comulFun x) = comulFun (map f x) := by
  have hf : f.comp (evalCoeff x) = evalCoeff (map f x) := by
    ext <;> simp [evalCoeff]
  rw [comulFun, comulFun, ← hf, map_comp f, map_comp (map f), RingHom.comp_apply]

/-- An operation on pairs that is natural for ring homomorphisms commutes with `Δ`. -/
private theorem comulFun_map₂ (op : ∀ {B : Type _} [CommRing B], B → B → B)
    (hop : ∀ {B C : Type _} [CommRing B] [CommRing C] (f : B →+* C) (x y : B),
      f (op x y) = op (f x) (f y))
    (x y : BigWittVector ⊤ R) : comulFun (op x y) = op (comulFun x) (comulFun y) := by
  obtain ⟨x, rfl⟩ := map_surjective (S := ⊤) (counit R) (counit_surjective R) x
  obtain ⟨y, rfl⟩ := map_surjective (S := ⊤) (counit R) (counit_surjective R) y
  rw [← hop, ← map_comulFun, ← map_comulFun, ← map_comulFun, ← hop]
  exact congrArg _ (eq_of_ghostComponent_eq fun n ↦ by
    simp only [hop, ghostComponent_comulFun])

/-- **The comultiplication of the big Witt vectors.** The natural ring homomorphism
`Δ : W(R) →+* W(W(R))` whose ghost components are the Frobenius endomorphisms:
`w_n(Δ(x)) = F_n(x)` (`ghostComponent_comul`). -/
def comul : BigWittVector ⊤ R →+* BigWittVector ⊤ (BigWittVector ⊤ R) :=
  RingHom.mk'
    { toFun := comulFun
      map_one' := by
        rw [← map_one (map (counit R)), ← map_comulFun, ← map_one (map (map (counit R)))]
        exact congrArg _ (eq_of_ghostComponent_eq fun n ↦ by
          simp only [ghostComponent_comulFun, map_one])
      map_mul' := comulFun_map₂ (· * ·) map_mul } (comulFun_map₂ (· + ·) map_add)

/-- The ghost components of `Δ(x)` are the Frobenius images of `x`. -/
@[simp]
theorem ghostComponent_comul (n : ℕ+) (x : BigWittVector ⊤ R) :
    ghostComponent n (comul x) = frobeniusEnd n x :=
  ghostComponent_comulFun n x

/-- The comultiplication is natural in the coefficient ring. -/
@[simp]
theorem comul_map (f : R →+* R') (x : BigWittVector ⊤ R) :
    comul (map f x) = map (map f) (comul x) :=
  (map_comulFun f x).symm

/-- The comultiplication sends the Teichmüller representative `[r]` to `[[r]]`. -/
@[simp]
theorem comul_teichmuller (r : R) :
    comul (teichmuller ⊤ r) = teichmuller ⊤ (teichmuller ⊤ r) := by
  obtain ⟨r, rfl⟩ := counit_surjective R r
  rw [← map_teichmuller, comul_map, ← map_teichmuller]
  exact congrArg _ (eq_of_ghostComponent_eq fun n ↦ by simp)

/-- **The first counit law**, `w_1 ∘ Δ = id`: the first Witt coordinate of `Δ(x)` is `x`. -/
@[simp]
theorem coeff_one_comul (x : BigWittVector ⊤ R) : (comul x).coeff 1 = x := by
  simpa using ghostComponent_comul 1 x

/-- Applying the ghost component `w_n` to the coordinates of `Δ(x)` gives `F_n(x)`. For `n = 1`
this is the second counit law `W(w_1) ∘ Δ = id`. -/
@[simp]
theorem map_ghostComponent_comul (n : ℕ+) (x : BigWittVector ⊤ R) :
    map (ghostComponent n) (comul x) = frobeniusEnd n x := by
  obtain ⟨x, rfl⟩ := map_surjective (S := ⊤) (counit R) (counit_surjective R) x
  have hc : (ghostComponent n).comp (map (counit R)) = (counit R).comp (ghostComponent n) :=
    RingHom.ext fun y ↦ ghostComponent_map n _ y
  rw [comul_map, ← RingHom.comp_apply, ← map_comp, hc, map_comp, RingHom.comp_apply,
    frobeniusEnd_map]
  exact congrArg _ (eq_of_ghostComponent_eq fun k ↦ by simp [mul_comm])

/-- The comultiplication commutes with the Frobenius endomorphisms. -/
theorem frobeniusEnd_comul (n : ℕ+) (x : BigWittVector ⊤ R) :
    frobeniusEnd n (comul x) = comul (frobeniusEnd n x) := by
  obtain ⟨x, rfl⟩ := map_surjective (S := ⊤) (counit R) (counit_surjective R) x
  rw [comul_map, frobeniusEnd_map, frobeniusEnd_map, comul_map]
  exact congrArg _ (eq_of_ghostComponent_eq fun k ↦ by
    simp [mul_comm])

/-- **Coassociativity of the comultiplication**: `W(Δ) ∘ Δ = Δ ∘ Δ`. -/
theorem map_comul_comul (x : BigWittVector ⊤ R) :
    map comul (comul x) = comul (comul x) := by
  obtain ⟨x, rfl⟩ := map_surjective (S := ⊤) (counit R) (counit_surjective R) x
  have hc : (comul (R := R)).comp (map (counit R)) = (map (map (counit R))).comp comul :=
    RingHom.ext fun y ↦ comul_map _ y
  rw [comul_map, comul_map, ← RingHom.comp_apply, ← map_comp, hc, map_comp,
    RingHom.comp_apply]
  exact congrArg _ (eq_of_ghostComponent_eq fun k ↦ by simp [frobeniusEnd_comul])

end TauCeti.BigWittVector
