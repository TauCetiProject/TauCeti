/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.KoszulComplex.Coordinate.Homology
public import TauCeti.RingTheory.KoszulComplex.MapCoefficients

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

open CoordinateDivision CoordinateProjection TauCeti.exteriorPower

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
theorem koszulDifferential_transferHomotopy_zero (l : List ι) (x : ⋀[S]^0 N) :
    exteriorPower.zeroEquiv S N (koszulDifferential ψ 0 (transferHomotopy c p f g m 0 l x)) =
      exteriorPower.zeroEquiv S N x -
        g (restrictList (projections p) l (f (exteriorPower.zeroEquiv S N x))) := by
  have hw : koszulDifferential ψ 0 (ExteriorAlgebra.wedgeLeft m 0 x) = ψ m • x :=
    LinearMap.congr_fun (koszulDifferential_comp_wedgeLeft_zero ψ m) x
  rw [transferHomotopy_apply, map_add, hw, koszulDifferential_mapCoefficients b c g φ ψ hg,
    koszulDifferential_homotopyList_zero, map_add, zeroEquiv_mapCoefficients, map_sub,
    zeroEquiv_projectList, zeroEquiv_mapCoefficients, map_sub, hgf, map_smul,
    smul_eq_mul, sub_mul, one_mul]
  abel

include hf hg in
/-- The transferred homotopy multiplies a positive-degree element by `u` if the
composite on coefficients acts by `u - ψ m` and the list kills the lifted element. -/
theorem transferHomotopy_koszulDifferential_add_of_projectList_eq_zero
    {u : S} (hu : ∀ r, g (f r) = (u - ψ m) * r) (l : List ι) (n : ℕ)
    (x : ⋀[S]^(n + 1) N)
    (hl : projectList (projections p) (n + 1) l (mapCoefficients c b f (n + 1) x) = 0) :
    transferHomotopy c p f g m n l (koszulDifferential ψ n x) +
      koszulDifferential ψ (n + 1) (transferHomotopy c p f g m (n + 1) l x) = u • x := by
  have hw : ExteriorAlgebra.wedgeLeft m n (koszulDifferential ψ n x) +
      koszulDifferential ψ (n + 1) (ExteriorAlgebra.wedgeLeft m (n + 1) x) = ψ m • x :=
    LinearMap.congr_fun (wedgeLeft_comp_koszulDifferential_add ψ m n) x
  rw [transferHomotopy_apply, transferHomotopy_apply, map_add,
    koszulDifferential_mapCoefficients b c g φ ψ hg,
    ← koszulDifferential_mapCoefficients c b f ψ φ hf,
    add_add_add_comm, hw, ← map_add, homotopyList_koszulDifferential_add,
    hl, sub_zero, mapCoefficients_mapCoefficients_eq_smul c b f g hu]
  exact (add_smul (u - ψ m) (ψ m) x).symm.trans (by rw [sub_add_cancel])

include hf hg hgf in
/-- For a list covering the basis, the transferred operator contracts positive degrees. -/
theorem transferHomotopy_koszulDifferential_add (l : List ι) (hl : ∀ i, i ∈ l) (n : ℕ)
    (x : ⋀[S]^(n + 1) N) :
    transferHomotopy c p f g m n l (koszulDifferential ψ n x) +
      koszulDifferential ψ (n + 1) (transferHomotopy c p f g m (n + 1) l x) = x := by
  simpa only [one_smul] using transferHomotopy_koszulDifferential_add_of_projectList_eq_zero
    c p f g m ψ hf hg hgf l n x (projectList_eq_zero (projections p) l hl n _)

include p hf hg in
/-- The coefficient multiplier, corrected by the value of the functional at `m`,
takes every positive-degree cycle to a boundary. -/
theorem smul_mem_range_of_transfer {u : S} (hu : ∀ r, g (f r) = (u - ψ m) * r)
    (n : ℕ) {x : ⋀[S]^(n + 1) N} (hx : koszulDifferential ψ n x = 0) :
    u • x ∈ LinearMap.range (koszulDifferential ψ (n + 1)) := by
  obtain ⟨l, hl⟩ := exists_projectList_eq_zero (projections p) n (mapCoefficients c b f _ x)
  refine ⟨transferHomotopy c p f g m (n + 1) l x, ?_⟩
  simpa only [hx, map_zero, zero_add] using
    transferHomotopy_koszulDifferential_add_of_projectList_eq_zero c p f g m ψ hf hg hu l n x hl

include p hf hg hgf in
/-- Positive-degree exactness over the second coefficient ring. -/
theorem exactAt_succ_of_transfer (n : ℕ) :
    (koszulComplex ψ).ExactAt (n + 1) := by
  rw [exactAt_succ_iff]
  intro x
  constructor
  · intro hx
    simpa only [one_smul, LinearMap.mem_range, Set.mem_range] using
      smul_mem_range_of_transfer c p f g m ψ hf hg hgf n hx
  · rintro ⟨y, rfl⟩
    exact koszulDifferential_koszulDifferential ψ n y

end TauCeti.koszulComplex
