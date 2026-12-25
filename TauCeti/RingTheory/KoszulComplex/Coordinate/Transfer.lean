/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.KoszulComplex.Coordinate.Homology
public import TauCeti.RingTheory.KoszulComplex.Coordinate.MapCoefficients

/-!
# Transferring the coordinate homotopy

Suppose that the two coefficient maps intertwine multiplication by the equations,
and their composite is multiplication by one modulo the equation ideal.
Transport the homotopy through the two maps and correct the discrepancy by an
exterior product. This allows the intermediate homotopy to leave the original domain.
-/

public section

noncomputable section

namespace TauCeti.koszulComplex

open CoordinateDivision

variable {R S M N ι : Type*} [CommRing R] [CommRing S] [AddCommGroup M]
  [AddCommGroup N] [Module R M] [Module S N] [LinearOrder ι]
  {b : Module.Basis ι R M} (c : Module.Basis ι S N)
  {φ : Module.Dual R M} (p : ∀ i, CoordinateDivision b φ i)
  (f : S →+ R) (g : R →+ S) (m : N)

/-- Transport through the ambient complex, with an exterior product correction. -/
def transferHomotopy (n : ℕ) (l : List ι) : ⋀[S]^n N →+ ⋀[S]^(n + 1) N :=
  (mapCoefficients b c g (n + 1)).comp
      ((homotopyList p n l).comp (mapCoefficients c b f n)) +
    (ExteriorAlgebra.wedgeLeft m n).toAddMonoidHom

theorem transferHomotopy_apply (n : ℕ) (l : List ι) (x : ⋀[S]^n N) :
    transferHomotopy c p f g m n l x =
      mapCoefficients b c g (n + 1) (homotopyList p n l (mapCoefficients c b f n x)) +
        ExteriorAlgebra.wedgeLeft m n x :=
  (rfl)

/-- Scalars fixed by the ambient substitutions act through the transferred homotopy. -/
theorem transferHomotopy_smul (n : ℕ) (l : List ι) {r : R} {s : S}
    (hf : ∀ a, f (s * a) = r * f a) (hg : ∀ a, g (r * a) = s * g a)
    (h : ∀ i ∈ l, (p i).subst r = r) (x : ⋀[S]^n N) :
    transferHomotopy c p f g m n l (s • x) = s • transferHomotopy c p f g m n l x := by
  rw [transferHomotopy_apply, mapCoefficients_smul _ _ _ hf, homotopyList_smul _ _ _ h,
    mapCoefficients_smul _ _ _ hg, map_smul, transferHomotopy_apply, smul_add]

variable (ψ : Module.Dual S N)
  (hf : ∀ i r, f (ψ (c i) * r) = φ (b i) * f r)
  (hg : ∀ i r, g (φ (b i) * r) = ψ (c i) * g r)
  (hgf : ∀ r, g (f r) = (1 - ψ m) * r)

include hg hgf in
/-- The remaining degree-zero term is obtained by transferring scalar substitution. -/
theorem differential_transferHomotopy_zero (l : List ι) (x : ⋀[S]^0 N) :
    exteriorPower.zeroEquiv S N (koszulDifferential ψ 0 (transferHomotopy c p f g m 0 l x)) =
      exteriorPower.zeroEquiv S N x -
        g (restrictList p l (f (exteriorPower.zeroEquiv S N x))) := by
  have hw : koszulDifferential ψ 0 (ExteriorAlgebra.wedgeLeft m 0 x) = ψ m • x :=
    LinearMap.congr_fun (koszulDifferential_comp_wedgeLeft_zero ψ m) x
  rw [transferHomotopy_apply, map_add, hw, differential_mapCoefficients b c g φ ψ hg,
    differential_homotopyList_zero, map_add, zeroEquiv_mapCoefficients, map_sub,
    zeroEquiv_projectList, zeroEquiv_mapCoefficients, map_sub, hgf, map_smul,
    smul_eq_mul, sub_mul, one_mul]
  abel

include hf hg hgf in
/-- For a list covering the basis, the transferred operator contracts positive degrees. -/
theorem transferHomotopy_identity (l : List ι) (hl : ∀ i, i ∈ l) (n : ℕ)
    (x : ⋀[S]^(n + 1) N) :
    transferHomotopy c p f g m n l (koszulDifferential ψ n x) +
      koszulDifferential ψ (n + 1) (transferHomotopy c p f g m (n + 1) l x) = x := by
  have hw : ExteriorAlgebra.wedgeLeft m n (koszulDifferential ψ n x) +
      koszulDifferential ψ (n + 1) (ExteriorAlgebra.wedgeLeft m (n + 1) x) = ψ m • x :=
    LinearMap.congr_fun (wedgeLeft_comp_koszulDifferential_add ψ m n) x
  rw [transferHomotopy_apply, transferHomotopy_apply, map_add,
    differential_mapCoefficients b c g φ ψ hg, ← differential_mapCoefficients c b f ψ φ hf,
    add_add_add_comm, hw, ← map_add, homotopyList_identity, projectList_eq_zero p l hl,
    sub_zero, mapCoefficients_comp_smul c b f g hgf]
  exact (add_smul (1 - ψ m) (ψ m) x).symm.trans (by rw [sub_add_cancel, one_smul])

include p hf hg hgf in
/-- Positive-degree exactness over the second coefficient ring. -/
theorem exactAt_succ_of_transfer [Finite ι] (n : ℕ) :
    (koszulComplex ψ).ExactAt (n + 1) := by
  let _ := Fintype.ofFinite ι
  rw [exactAt_succ_iff]
  intro x
  constructor
  · intro hx
    refine ⟨transferHomotopy c p f g m (n + 1) Finset.univ.toList x, ?_⟩
    simpa only [hx, map_zero, zero_add] using
      transferHomotopy_identity c p f g m ψ hf hg hgf Finset.univ.toList (by simp) n x
  · rintro ⟨y, rfl⟩
    exact koszulDifferential_koszulDifferential ψ n y

end TauCeti.koszulComplex
