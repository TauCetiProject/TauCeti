/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.RingTheory.Nakayama
import TauCeti.Algebra.MvPolynomial.Eval

/-!
# Evaluation of polynomial ideals modulo a product of ideals

For an ideal `I` in the Jacobson radical and a finitely generated ideal `K`,
`le_map_eval_iff_quotient` detects containment of `K` in an evaluated polynomial
ideal modulo `I * K`. Under this containment, `map_eval_eq_of_le_jacobson`
gives equality at points congruent modulo `I * K`.

## References

The containment argument uses Nakayama's lemma in the form
`Submodule.le_of_le_smul_of_le_jacobson`. The bound for the application to
Jacobian ideals occurs in Renée Elkik, *Solutions d'équations à coefficients
dans un anneau hensélien*, Ann. Sci. École Norm. Sup. (4) 6 (1973), §II,
Théorème 2, p. 560.
-/

public section

namespace MvPolynomial

variable {R ι : Type*} [CommRing R]

/-- If the evaluated ideal contains a finitely generated ideal `K`, it is unchanged
under coordinatewise congruence modulo `I * K` for `I` in the Jacobson radical. -/
theorem map_eval_eq_of_le_jacobson (H : Ideal (MvPolynomial ι R)) {I K : Ideal R}
    (hI : I ≤ Ring.jacobson R) (hK : K.FG) {x y : ι → R}
    (hxy : ∀ i, x i - y i ∈ I * K) (hx : K ≤ H.map (eval x)) :
    H.map (eval x) = H.map (eval y) := by
  have hy : K ≤ H.map (eval y) := by
    refine Submodule.le_of_le_smul_of_le_jacobson hK hI (hx.trans ?_)
    rw [Ideal.smul_eq_mul, Ideal.map_le_iff_le_comap]
    intro p hp
    exact Submodule.mem_sup.mpr ⟨_, Ideal.mem_map_of_mem (eval y) hp, _,
      eval_sub_eval_mem p hxy, (add_comm _ _).trans (sub_add_cancel _ _)⟩
  have transfer {a b : ι → R} (hab : ∀ i, a i - b i ∈ I * K)
      (hb : K ≤ H.map (eval b)) : H.map (eval a) ≤ H.map (eval b) := by
    rw [Ideal.map_le_iff_le_comap]
    intro p hp
    have h := (H.map (eval b)).add_mem
      (hb (Ideal.mul_le_right (eval_sub_eval_mem p hab))) (Ideal.mem_map_of_mem (eval b) hp)
    rw [sub_add_cancel] at h
    exact h
  exact le_antisymm (transfer hxy hy) (transfer (fun i => by
    rw [← neg_sub]
    exact (I * K).neg_mem (hxy i)) hx)

/-- For `I` in the Jacobson radical and finitely generated `K`, the evaluated ideal
contains `K` exactly when evaluation at the residue point modulo `I * K` contains
the image of `K`. -/
theorem le_map_eval_iff_quotient (H : Ideal (MvPolynomial ι R)) {I K : Ideal R}
    (hI : I ≤ Ring.jacobson R) (hK : K.FG) (x : ι → R) :
    K ≤ H.map (eval x) ↔ K.map (Ideal.Quotient.mk (I * K)) ≤
      H.map (eval₂Hom (Ideal.Quotient.mk (I * K)) (Ideal.Quotient.mk (I * K) ∘ x)) := by
  have heval : (Ideal.Quotient.mk (I * K)).comp (eval x) =
      eval₂Hom (Ideal.Quotient.mk (I * K)) (Ideal.Quotient.mk (I * K) ∘ x) :=
    RingHom.ext fun p => eval₂_comp (Ideal.Quotient.mk (I * K)) x p
  rw [← heval, ← Ideal.map_map, Ideal.map_le_iff_le_comap,
    Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
  refine ⟨fun h => h.trans le_sup_left, fun h => ?_⟩
  rw [← Ideal.smul_eq_mul] at h
  exact Submodule.le_of_le_smul_of_le_jacobson hK hI h

end MvPolynomial
