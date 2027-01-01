/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Total.Convergence
public import TauCeti.Topology.Sheaves.Cech.Hypercohomology
public import TauCeti.Topology.Sheaves.Cech.Hypercohomology.SpectralSequence
import TauCeti.Algebra.Category.ModuleCat.AB

/-!
# Strong convergence of the internal-degree spectral sequence of Čech hypercohomology

Let `P` be a presheaf of integer-graded complexes on a topological space `X` which vanishes below
some degree `b`. Its internal-degree spectral sequence
(`TauCeti.Topology.cechHypercohomologySpectralSequence`), whose first page consists of the Čech
cohomology of the terms of `P`, converges strongly to the Čech hypercohomology of `P`
(`TauCeti.Topology.cechHypercohomologySpectralSequenceStrongConvergence`):
`E₁^{s,t} = H^t(X; P^s) ⟹ H^{s+t}(X; P)` in the classical indexing by the internal degree `s` and
the Čech degree `t`.

The abutment is `H^n(X; P)`, filtered by the images of the Čech hypercohomology of the brutal
truncations `σ^{≥ s} P` (`TauCeti.Topology.filteredCechHypercohomology`). The spectral sequence is
indexed as in Mathlib, by positions `(p, q)` of total degree `n = p + q`, where the internal degree
is `s = -q-1`. So the step `p` of the filtration in degree `n` is the image for `s = p - n - 1`. It
is everything for `s ≤ b` and zero for `s > n`, and the filtration is finite
(`TauCeti.CategoryTheory.filteredCechHypercohomology_presheafStupidFiltrationCocone_step_eq_top`
and `TauCeti.CategoryTheory.filteredCechHypercohomology_presheafStupidFiltrationCocone_step_eq_bot`,
which apply directly).

The convergence is uniform in each total degree: in the total degree `n`, the spectral sequence
stabilises at all positions from the page `max 2 (n - b + 3)` on
(`TauCeti.Topology.stabilisesAt_cechHypercohomologySpectralSequence`), which is the page
`max 1 (n - b + 2)` in the classical numbering. The pages vanish outside the range `b ≤ s ≤ n`
(`TauCeti.Topology.isZero_cechHypercohomologySpectralSequence_page_X_of_lt` and
`TauCeti.Topology.isZero_cechHypercohomologySpectralSequence_page_X_of_lt_bound`).

Only exact colimits over point-neighborhood covers are needed. Exact products, which the
identification of the first page uses, are not.

## Main definitions

* `TauCeti.Topology.filteredCechHypercohomology P n`: the Čech hypercohomology of `P` in degree
  `n`, filtered by the images of that of the brutal truncations of `P`.
* `TauCeti.Topology.cechHypercohomologySpectralSequenceStrongConvergence`: strong convergence of the
  internal-degree spectral sequence.

## References

* The Stacks Project, Cohomology of Sheaves, §20.25, for the total Čech complexes and the Čech
  hypercohomology of bounded-below complexes.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994,
  Theorem 5.5.1, for the convergence of the spectral sequence of a bounded filtration.
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace TauCeti.CategoryTheory

universe v' u u'

namespace TauCeti.Topology

variable {X : Type u} [TopologicalSpace X] {A : Type u'} [Category.{v'} A] [Abelian A]
  [HasProducts.{u} A] [HasCoproducts.{0} A] [HasColimitsOfShape (PointOpenCover X) A]
  (P : (Opens X)ᵒᵖ ⥤ CochainComplex A ℤ)

/-- The Čech hypercohomology `H^n(X; P)`, with its decreasing filtration by internal degree: the
step `p` is the image of `H^n(X; σ^{≥ p-n-1} P)`. -/
abbrev filteredCechHypercohomology (n : ℤ) : FilteredObject A ℤᵒᵖ :=
  TauCeti.CategoryTheory.filteredCechHypercohomology PointOpenCover.toFormalCoproduct
    (fun _ _ h ↦ h) n (presheafStupidFiltrationCocone P)

/-- The object underlying `filteredCechHypercohomology P n` is the Čech hypercohomology of `P`. -/
example (n : ℤ) : (filteredCechHypercohomology P n).X = (cechHypercohomology X A n).obj P := rfl

variable [HasExactColimitsOfShape (PointOpenCover X) A]

/-- The object at `(p, q)` of every page of the internal-degree spectral sequence of Čech
hypercohomology vanishes when the total degree `p + q` is below the internal degree `-q-1`: there is
no Čech cohomology in negative degrees. -/
theorem isZero_cechHypercohomologySpectralSequence_page_X_of_lt (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ)
    (h : pq.1 + pq.2 < -(pq.2 + 1)) :
    IsZero (((cechHypercohomologySpectralSequence X A P).page r).X pq) :=
  isZero_cechTotalSpectralSequence_presheafStupidFiltration_page_X_of_lt _ _ P r hr pq h

variable {P} {b : ℤ} (hP : ∀ U q, q < b → IsZero ((P.obj U).X q))
include hP

/-- If `P` vanishes below the degree `b`, the object at `(p, q)` of every page of the
internal-degree spectral sequence of Čech hypercohomology vanishes when the internal degree `-q-1`
is below `b`. -/
theorem isZero_cechHypercohomologySpectralSequence_page_X_of_lt_bound (r : ℤ) (hr : 2 ≤ r)
    (pq : ℤ × ℤ) (h : -(pq.2 + 1) < b) :
    IsZero (((cechHypercohomologySpectralSequence X A P).page r).X pq) :=
  isZero_cechTotalSpectralSequence_presheafStupidFiltration_page_X_of_lt_bound _ _ hP r hr pq h

/-- **Uniform stabilisation.** If `P` vanishes below the degree `b`, the internal-degree spectral
sequence of Čech hypercohomology stabilises at every position of total degree `p + q` from every
page `r ≥ 2` with `r ≥ p + q - b + 3`. In the classical numbering, where this page is called
`r - 1`, the differentials of total degree `n` vanish from the page `n - b + 2` on. -/
theorem stabilisesAt_cechHypercohomologySpectralSequence (pq : ℤ × ℤ) {r : ℤ} (hr : 2 ≤ r)
    (hrb : pq.1 + pq.2 - b + 3 ≤ r) :
    (cechHypercohomologySpectralSequence X A P).StabilisesAt pq r hr :=
  stabilisesAt_cechTotalSpectralSequence_presheafStupidFiltration _ _ hP pq hr hrb

/-- **Strong convergence of the internal-degree spectral sequence of Čech hypercohomology.** If the
presheaf of complexes `P` vanishes below some degree `b`, its internal-degree spectral sequence
converges strongly, in every total degree `n`, to the Čech hypercohomology `H^n(X; P)`, filtered by
the images of `H^n(X; σ^{≥ s} P)`. In the classical indexing this is
`E₁^{s,t} = H^t(X; P^s) ⟹ H^{s+t}(X; P)`. -/
def cechHypercohomologySpectralSequenceStrongConvergence :
    (cechHypercohomologySpectralSequence X A P).StrongConvergence
      (TauCeti.BidegreeAssignment.cohomological 2) Set.univ (filteredCechHypercohomology P) :=
  presheafStupidFiltrationStrongConvergence _ _ hP

/-- Over a ring, for a presheaf of complexes of modules vanishing below the degree `b`, the graded
piece of `H^{p+q}(X; P)` at `p` is the object at `(p, q)` of every page `r ≥ max 2 (p + q - b + 3)`:
filtered colimits of modules are exact. -/
example (R : Type u) [Ring R] (P : (Opens X)ᵒᵖ ⥤ CochainComplex (ModuleCat.{u} R) ℤ)
    (hP : ∀ U q, q < b → IsZero ((P.obj U).X q)) (pq : ℤ × ℤ) (r : ℤ) (hr : 2 ≤ r)
    (hrb : pq.1 + pq.2 - b + 3 ≤ r) :
    (FilteredObject.gr pq.1).obj (filteredCechHypercohomology P (pq.1 + pq.2)) ≅
      ((cechHypercohomologySpectralSequence X (ModuleCat.{u} R) P).page r).X pq :=
  (cechHypercohomologySpectralSequenceStrongConvergence hP).grIsoPageXOfStabilisesAt pq
    (Set.mem_univ _) r hr (stabilisesAt_cechHypercohomologySpectralSequence hP pq hr hrb)

end TauCeti.Topology
