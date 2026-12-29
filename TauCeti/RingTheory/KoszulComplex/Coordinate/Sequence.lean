/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.KoszulComplex.Coordinate.Homotopy

/-!
# Composing coordinate homotopies

Successive substitutions give a chain map P. Telescope the single-coordinate
identities along a list to obtain a homotopy from the identity to P.
Neither a prescribed order nor commutativity of the substitutions is needed.
-/

public section

noncomputable section

namespace TauCeti.koszulComplex.CoordinateProjection

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {b : Module.Basis ι R M} {φ : Module.Dual R M}
  (p : ∀ i, CoordinateProjection b φ i)

/-- Successive substitutions on scalars, in list order. -/
def restrictList : List ι → R →+* R
  | [] => RingHom.id _
  | i :: l => (restrictList l).comp (p i).subst

@[simp] theorem restrictList_nil (r : R) : restrictList p [] r = r :=
  (rfl)

@[simp] theorem restrictList_cons (i : ι) (l : List ι) (r : R) :
    restrictList p (i :: l) r = restrictList p l ((p i).subst r) :=
  (rfl)

/-- Successive substitutions on the Koszul complex. -/
def projectList (n : ℕ) : List ι → (⋀[R]^n M →+ ⋀[R]^n M)
  | [] => AddMonoidHom.id _
  | i :: l => (projectList n l).comp ((p i).project n).toAddMonoidHom

@[simp] theorem projectList_nil (n : ℕ) (x : ⋀[R]^n M) : projectList p n [] x = x :=
  (rfl)

@[simp] theorem projectList_cons (n : ℕ) (i : ι) (l : List ι) (x : ⋀[R]^n M) :
    projectList p n (i :: l) x = projectList p n l ((p i).project n x) :=
  (rfl)

theorem projectList_smul (n : ℕ) (l : List ι) (r : R) (x : ⋀[R]^n M) :
    projectList p n l (r • x) = restrictList p l r • projectList p n l x := by
  induction l generalizing r x with
  | nil => simp
  | cons i l ih => rw [projectList_cons, map_smulₛₗ, ih, restrictList_cons, projectList_cons]

@[simp] theorem zeroEquiv_projectList (l : List ι) (x : ⋀[R]^0 M) :
    exteriorPower.zeroEquiv R M (projectList p 0 l x) =
      restrictList p l (exteriorPower.zeroEquiv R M x) := by
  induction l generalizing x with
  | nil => simp
  | cons i l ih => rw [projectList_cons, ih, (p i).zeroEquiv_project, restrictList_cons]

/-- Successive coordinate projections form a chain map, in any order. -/
theorem koszulDifferential_projectList (n : ℕ) (l : List ι) (x : ⋀[R]^(n + 1) M) :
    koszulDifferential φ n (projectList p (n + 1) l x) =
      projectList p n l (koszulDifferential φ n x) := by
  induction l generalizing x with
  | nil => simp
  | cons i l ih => rw [projectList_cons, ih, (p i).koszulDifferential_project, projectList_cons]

end TauCeti.koszulComplex.CoordinateProjection

namespace TauCeti.koszulComplex.CoordinateDivision

open CoordinateProjection

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {b : Module.Basis ι R M} {φ : Module.Dual R M}
  (p : ∀ i, CoordinateDivision b φ i)

/-- The projections underlying a family of coordinate divisions. -/
abbrev projections (i : ι) : CoordinateProjection b φ i :=
  (p i).toCoordinateProjection

/-- Sum of the successive degree-raising operators, acting after the preceding
coordinates have been set to zero. -/
def homotopyList (n : ℕ) : List ι → (⋀[R]^n M →+ ⋀[R]^(n + 1) M)
  | [] => 0
  | i :: l => (p i).homotopy n + (homotopyList n l).comp ((p i).project n).toAddMonoidHom

@[simp] theorem homotopyList_nil (n : ℕ) (x : ⋀[R]^n M) : homotopyList p n [] x = 0 :=
  (rfl)

@[simp] theorem homotopyList_cons (n : ℕ) (i : ι) (l : List ι) (x : ⋀[R]^n M) :
    homotopyList p n (i :: l) x =
      (p i).homotopy n x + homotopyList p n l ((p i).project n x) :=
  (rfl)

/-- Coefficients fixed by the substitutions pass through the whole homotopy. -/
theorem homotopyList_smul (n : ℕ) (l : List ι) {r : R} (h : ∀ i ∈ l, (p i).subst r = r)
    (x : ⋀[R]^n M) :
    homotopyList p n l (r • x) = r • homotopyList p n l x := by
  induction l generalizing x with
  | nil => simp
  | cons i l ih =>
    have hi := h i List.mem_cons_self
    rw [homotopyList_cons, (p i).homotopy_smul n hi, map_smulₛₗ, hi,
      ih (fun j hj ↦ h j (List.mem_cons_of_mem _ hj)), homotopyList_cons, smul_add]

/-- Bundle the homotopy as a linear map over any coefficient ring fixed by the
substitutions, acting by restriction of scalars. -/
def linearHomotopy {S : Type*} [Semiring S] (a : S →+* R)
    (n : ℕ) (l : List ι) (h : ∀ i ∈ l, ∀ r, (p i).subst (a r) = a r) :
    letI := Module.compHom (⋀[R]^n M) a
    letI := Module.compHom (⋀[R]^(n + 1) M) a
    ⋀[R]^n M →ₗ[S] ⋀[R]^(n + 1) M := by
  letI := Module.compHom (⋀[R]^n M) a
  letI := Module.compHom (⋀[R]^(n + 1) M) a
  exact
    { toFun := homotopyList p n l
      map_add' := map_add _
      map_smul' := fun r x ↦ homotopyList_smul p n l (r := a r) (fun i hi ↦ h i hi r) x }

@[simp] theorem linearHomotopy_apply {S : Type*} [Semiring S] (a : S →+* R)
    (n : ℕ) (l : List ι) (h : ∀ i ∈ l, ∀ r, (p i).subst (a r) = a r) (x : ⋀[R]^n M) :
    linearHomotopy p a n l h x = homotopyList p n l x :=
  (rfl)

/-- In degree zero the homotopy recovers the difference from successive substitutions. -/
theorem koszulDifferential_homotopyList_zero (l : List ι) (x : ⋀[R]^0 M) :
    koszulDifferential φ 0 (homotopyList p 0 l x) = x - projectList (projections p) 0 l x := by
  induction l generalizing x with
  | nil => simp
  | cons i l ih =>
    rw [homotopyList_cons, map_add, (p i).koszulDifferential_homotopy_zero, ih, projectList_cons]
    abel

/-- In positive degrees `H d + d H = 1 - P` for the composite projection. -/
theorem homotopyList_koszulDifferential_add (n : ℕ) (l : List ι) (x : ⋀[R]^(n + 1) M) :
    homotopyList p n l (koszulDifferential φ n x) +
      koszulDifferential φ (n + 1) (homotopyList p (n + 1) l x) =
    x - projectList (projections p) (n + 1) l x := by
  induction l generalizing x with
  | nil => simp
  | cons i l ih =>
    rw [homotopyList_cons, homotopyList_cons, map_add,
      ← (p i).koszulDifferential_project, projectList_cons, add_add_add_comm,
      (p i).homotopy_koszulDifferential_add, ih]
    abel

end TauCeti.koszulComplex.CoordinateDivision
