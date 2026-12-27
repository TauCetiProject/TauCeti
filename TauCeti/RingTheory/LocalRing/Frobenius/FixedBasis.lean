/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.FixedPoints.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
import TauCeti.GroupTheory.FixedSubgroup.Lang
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.AdicCompletion.Noetherian
import TauCeti.RingTheory.AdicCompletion.SemilinearFixedPoints
import TauCeti.RingTheory.LocalRing.Frobenius.Lift

/-!
# Lifting fixed vectors of Frobenius modules over a complete local ring

Let `O` be a complete local ring with finitely generated maximal ideal and algebraically closed
residue field of characteristic `p`, and let `φ` be an endomorphism of `O` which lifts the
`p ^ f`-power Frobenius of the residue field, with `f ≠ 0`; for instance `O = W(k)` for an
algebraically closed field `k`, with the Witt vector Frobenius. This file shows that fixed vectors
lift along surjections of finite `O`-modules with `φ`-semilinear endomorphisms. The endomorphisms
need not be étale, that is, their images need not span; for étale ones on finite projective modules,
`LinearMap.exists_basis_isFixedPt_of_residue_eq_pow` gives a basis of fixed vectors.

The ring `O` is Noetherian, so the kernel `K` of the surjection is again finite and complete, and
`Φ - 1` is surjective on `K` (`LinearMap.surjective_sub_id_of_residue_eq_pow`). So a preimage of a
fixed vector can be corrected by an element of `K`
(`AddMonoidHom.exists_fixed_lift_of_surjective_sub_id`).

## Main results

* `LinearMap.exists_isFixedPt_apply_eq_of_residue_eq_pow`: fixed vectors lift along surjections.

## References

* N. M. Katz, *p-adic properties of modular schemes and modular forms*, in *Modular functions of
  one variable III*, Lecture Notes in Math. 350, Springer, 1973, §4.1.
* J.-M. Fontaine, *Représentations p-adiques des corps locaux I*, in *The Grothendieck
  Festschrift II*, Progr. Math. 87, Birkhäuser, 1990, §A.1.2.
-/

public section

open Function IsLocalRing

namespace LinearMap

variable {O M N : Type*} [CommRing O] [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O]
  {p f : ℕ} [CharP (ResidueField O) p] [IsAlgClosed (ResidueField O)] {φ : O →+* O}
  [AddCommGroup M] [Module O M] [Module.Finite O M]

/-- **Fixed vectors lift along surjections.** Let `O` be a complete local ring with finitely
generated maximal ideal and algebraically closed residue field of characteristic `p`, and let `φ`
be an endomorphism of `O` which lifts the `p ^ f`-power Frobenius, with `f ≠ 0`. Let `g : M → N` be
a surjective linear map of finite `O`-modules intertwining `φ`-semilinear endomorphisms `Φ` of `M`
and `Ψ` of `N`. Every vector of `N` fixed by `Ψ` is the image of a vector of `M` fixed by `Φ`. -/
theorem exists_isFixedPt_apply_eq_of_residue_eq_pow [AddCommGroup N] [Module O N]
    (h𝔪 : (maximalIdeal O).FG) (hf : f ≠ 0)
    (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) {Φ : M →ₛₗ[φ] M} {Ψ : N →ₛₗ[φ] N}
    {g : M →ₗ[O] N} (hg : Surjective g) (hΦΨ : ∀ x, g (Φ x) = Ψ (g x)) {y : N}
    (hy : IsFixedPt Ψ y) : ∃ x, IsFixedPt Φ x ∧ g x = y := by
  have : Fact p.Prime := ⟨TauCeti.IsLocalRing.prime_of_residue_eq_pow hf hφ⟩
  -- `O` is Noetherian, so the kernel of `g` is finite and complete
  have : IsNoetherianRing (O ⧸ maximalIdeal O) :=
    inferInstanceAs (IsNoetherianRing (ResidueField O))
  have : IsNoetherianRing O := Ideal.isNoetherianRing_of_isAdicComplete _ h𝔪
  have : IsAdicComplete (maximalIdeal O) (ker g) := .of_finite _ _
  -- `Φ - 1` is surjective on the kernel, so a preimage of `y` can be corrected by an element of it
  have hK : ker g ≤ (ker g).comap Φ := fun z hz ↦ by simp [hΦΨ, mem_ker.1 hz]
  exact g.toAddMonoidHom.exists_fixed_lift_of_surjective_sub_id (ker g).subtype.toAddMonoidHom
    g.exact_subtype_ker_map (Φ.restrict hK).toAddMonoidHom Φ.toAddMonoidHom Ψ.toAddMonoidHom hΦΨ
    (fun _ ↦ rfl) (surjective_sub_id_of_residue_eq_pow h𝔪 hf hφ (Φ.restrict hK)) (hg y) hy

end LinearMap
