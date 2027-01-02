/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.Projective.Semilinear
public import TauCeti.RepresentationTheory.RestrictScalars
public import TauCeti.RingTheory.Etale.Torsor.Basic

import Mathlib.RingTheory.Flat.Stability
import TauCeti.Algebra.Module.Projective.TensorProduct
import TauCeti.RingTheory.Flat.TensorProduct

/-!
# Finite étale torsors as modules over the group algebra

Let `B` be a finite étale `G`-torsor over `A`, so that `Spec B → Spec A` is an étale Galois cover
with group `G`. Then `G` acts on `B`, and `B` is a module over the group algebra `A[G]`. This file
shows that `B` is a projective `A[G]`-module. More generally, for a ring `Λ` over which `A` is
projective, `B` is projective over `Λ[G]`. For commutative `G` and `A` flat over `Λ`, `B` is flat
over `Λ[G]`. If `G` is moreover a `p`-group and `Λ` is an Artinian local ring in which `p` is not a
unit, then `B` is free over `Λ[G]`, of arbitrary rank. For instance, for a field `Λ = k` of
characteristic `p` and a `k`-algebra `A`, the coordinate ring of a `G`-torsor over `A` is a free
`k[G]`-module. For `Λ = O ⧸ ϖⁿ`, with `O` a discrete valuation ring of residue characteristic `p`
and `n ≥ 1`, and `A` flat over `O ⧸ ϖⁿ`, it is a free `(O ⧸ ϖⁿ)[G]`-module.

No assumption is made on the order of `G`: by the Chase–Harrison–Rosenberg criterion a torsor has
an element `c` of trace `∑ g, g • c = 1`
(`TauCeti.Algebra.IsFiniteEtaleTorsor.exists_sum_smul_eq_one`). Multiplication by `c` is a
`Λ`-linear endomorphism of `B` whose sum of conjugates `∑_g g⁻¹ c (g ·)` is the identity, so `B` is
projective over `Λ[G]` as soon as it is projective over `Λ`
(`TauCeti.MonoidAlgebra.projective_of_sum_smul_eq_one`). For commutative `G`, the same endomorphism
makes `B` a retract of the induced module `Λ[G] ⊗[Λ] B`, so `B` is flat over `Λ[G]` as soon as it is
flat over `Λ` (`TauCeti.MonoidAlgebra.flat_of_sum_smul_eq_one`).
The `Λ[G]`-module structure on `B` is any one in which `g ∈ G` acts through the given action;
Mathlib's `Representation.asModule` provides one.

The same holds for the coefficient modules `B ⊗[A] N`, with `G` acting through `B`: they are
projective over `Λ[G]` as soon as `N` is projective over `Λ`, and, for commutative `G`, flat over
`Λ[G]` as soon as `N` is flat over `Λ`; no projectivity or flatness of `A` over `Λ` is needed
there. These are the modules appearing in the Čech complex of an étale Galois cover with
coefficients in `N`.

## Main results

* `TauCeti.Algebra.IsFiniteEtaleTorsor.projective_monoidAlgebra`: `B` is projective over `Λ[G]`
  if `A` is projective over `Λ`; for `Λ = A`, `B` is projective over `A[G]`.
* `TauCeti.Algebra.IsFiniteEtaleTorsor.flat_monoidAlgebra`: for commutative `G`, `B` is flat over
  `Λ[G]` if `A` is flat over `Λ`.
* `TauCeti.Algebra.IsFiniteEtaleTorsor.free_monoidAlgebra_of_isPGroup`: for a commutative
  `p`-group `G` and an Artinian local ring `Λ` in which `p` is not a unit, `B` is free over `Λ[G]`
  if `A` is flat over `Λ`.
* `TauCeti.Algebra.IsFiniteEtaleTorsor.projective_tensorProduct_monoidAlgebra`: for an `A`-module
  `N` projective over `Λ`, `B ⊗[A] N` is projective over `Λ[G]`.
* `TauCeti.Algebra.IsFiniteEtaleTorsor.flat_tensorProduct_monoidAlgebra`: for commutative `G` and
  an `A`-module `N` flat over `Λ`, `B ⊗[A] N` is flat over `Λ[G]`.
* `TauCeti.Algebra.IsFiniteEtaleTorsor.free_tensorProduct_monoidAlgebra_of_isPGroup`: for a
  commutative `p`-group `G`, an Artinian local ring `Λ` in which `p` is not a unit and an
  `A`-module `N` flat over `Λ`, `B ⊗[A] N` is free over `Λ[G]`.

## References

* S. U. Chase, D. K. Harrison, A. Rosenberg, *Galois theory and Galois cohomology of commutative
  rings*, Mem. Amer. Math. Soc. 52 (1965), Theorem 1.3 and Lemma 4.1.
* G. Boxer and V. Pilloni, *Higher Hida theory for Siegel modular forms*, Invent. Math. 244
  (2026), Lemma 2.6.11.
* F. Calegari and D. Geraghty, *Modularity lifting beyond the Taylor–Wiles method*,
  Invent. Math. 211 (2018), Lemma 7.7.
-/

public section

namespace TauCeti.Algebra.IsFiniteEtaleTorsor

open _root_.MonoidAlgebra

/-- If `g ∈ G` acts on `B` through `single g 1`, then it acts semilinearly on the `B`-module `B`. -/
private theorem single_smul_smul {G B Λ : Type*} [Group G] [CommSemiring Λ] [Semiring B]
    [MulSemiringAction G B] [Module (MonoidAlgebra Λ G) B]
    (h : ∀ (g : G) (b : B), single g (1 : Λ) • b = g • b) (g : G) (b v : B) :
    single g (1 : Λ) • b • v = (g • b) • single g (1 : Λ) • v := by
  simp only [h, smul_eq_mul, smul_mul']

section Group

variable {G A B : Type*} [Group G] [CommRing A] [CommRing B] [Algebra A B]
  [MulSemiringAction G B] [SMulCommClass G A B]

variable [Finite G] [IsFiniteEtaleTorsor G A B]

variable (A) in
include A in
/-- **A finite étale torsor is projective over the group algebra.** Let `B` be a finite étale
`G`-torsor over `A` and `Λ` a ring over which `A` is projective, for instance `Λ = A`. Then `B` is
projective over `Λ[G]`, for any `Λ[G]`-module structure on `B` in which `g` acts through the
action of `G`. -/
theorem projective_monoidAlgebra {Λ : Type*} [CommRing Λ] [Algebra Λ A] [Algebra Λ B]
    [IsScalarTower Λ A B] [Module.Projective Λ A] [Module (MonoidAlgebra Λ G) B]
    [IsScalarTower Λ (MonoidAlgebra Λ G) B] (h : ∀ (g : G) (b : B), single g (1 : Λ) • b = g • b) :
    Module.Projective (MonoidAlgebra Λ G) B :=
  have := Fintype.ofFinite G
  have := projective G A B
  have := Module.Projective.trans Λ A B
  MonoidAlgebra.projective_of_sum_smul_eq_one (exists_sum_smul_eq_one G A B) (single_smul_smul h)

end Group

section CommGroup

variable {G A B : Type*} [CommGroup G] [Finite G] [CommRing A] [CommRing B] [Algebra A B]
  [MulSemiringAction G B] [SMulCommClass G A B] [IsFiniteEtaleTorsor G A B] {Λ : Type*}

variable (A) in
include A in
/-- **A finite étale torsor under a commutative group is flat over the group algebra.** Let `B` be
a finite étale `G`-torsor over `A`, for a commutative group `G`, and `Λ` a ring over which `A` is
flat. Then `B` is flat over `Λ[G]`, for any `Λ[G]`-module structure on `B` in which `g` acts through
the action of `G`. -/
theorem flat_monoidAlgebra [CommRing Λ] [Algebra Λ A] [Algebra Λ B] [IsScalarTower Λ A B]
    [Module.Flat Λ A] [Module (MonoidAlgebra Λ G) B] [IsScalarTower Λ (MonoidAlgebra Λ G) B]
    (h : ∀ (g : G) (b : B), single g (1 : Λ) • b = g • b) :
    Module.Flat (MonoidAlgebra Λ G) B :=
  have := Fintype.ofFinite G
  have := (‹IsFiniteEtaleTorsor G A B›).faithfullyFlat
  have := Module.Flat.trans Λ A B
  MonoidAlgebra.flat_of_sum_smul_eq_one (exists_sum_smul_eq_one G A B) (single_smul_smul h)

variable (A) in
include A in
/-- **A finite étale torsor under a commutative `p`-group is free over the group algebra.** Let `B`
be a finite étale `G`-torsor over `A`, for a finite commutative `p`-group `G`, and let `Λ` be an
Artinian local ring in which `p` is not a unit, over which `A` is flat. Then `B` is free over
`Λ[G]`, of arbitrary rank, for any `Λ[G]`-module structure on `B` in which `g` acts through the
action of `G`. Examples are a field `Λ` of characteristic `p`, and `Λ = O ⧸ ϖⁿ` for a discrete
valuation ring `O` of residue characteristic `p` and `n ≥ 1`. -/
theorem free_monoidAlgebra_of_isPGroup [CommRing Λ] [Algebra Λ A] [Algebra Λ B]
    [IsScalarTower Λ A B] [Module.Flat Λ A] [Module (MonoidAlgebra Λ G) B]
    [IsScalarTower Λ (MonoidAlgebra Λ G) B] [IsLocalRing Λ] [IsArtinianRing Λ] {p : ℕ}
    [Fact p.Prime] (hp : ¬IsUnit (p : Λ)) (hG : IsPGroup p G)
    (h : ∀ (g : G) (b : B), single g (1 : Λ) • b = g • b) :
    Module.Free (MonoidAlgebra Λ G) B :=
  have := Fintype.ofFinite G
  have := (‹IsFiniteEtaleTorsor G A B›).faithfullyFlat
  have := Module.Flat.trans Λ A B
  MonoidAlgebra.free_of_sum_smul_eq_one_of_isPGroup hp hG (exists_sum_smul_eq_one G A B)
    (single_smul_smul h)

end CommGroup

section Coefficients

open _root_.TensorProduct

/-- If `g ∈ G` acts on `B ⊗[A] N` through the left factor, then it acts semilinearly on the
`B`-module `B ⊗[A] N`. -/
private theorem single_smul_smul_tmul {G A B N Λ : Type*} [Group G] [CommRing A] [CommRing B]
    [Algebra A B] [MulSemiringAction G B] [CommSemiring Λ] [AddCommMonoid N] [Module A N]
    [Module (MonoidAlgebra Λ G) (B ⊗[A] N)]
    (h : ∀ (g : G) (b : B) (n : N), single g (1 : Λ) • (b ⊗ₜ[A] n) = (g • b) ⊗ₜ[A] n) (g : G)
    (b : B) (x : B ⊗[A] N) : single g (1 : Λ) • b • x = (g • b) • single g (1 : Λ) • x := by
  induction x using TensorProduct.inductionOn with
  | tmul b' n => simp [h, smul_tmul', smul_mul']
  | add x y hx hy => simp only [smul_add, hx, hy]

section Group

variable {G A B N Λ : Type*} [Group G] [Finite G] [CommRing A] [CommRing B] [Algebra A B]
  [MulSemiringAction G B] [SMulCommClass G A B] [IsFiniteEtaleTorsor G A B]

/-- **Coefficient modules of a torsor are projective over the group algebra.** Let `B` be a finite
étale `G`-torsor over `A` and `N` an `A`-module which is projective over a ring `Λ` below `A`. Then
`B ⊗[A] N`, on which `G` acts through `B`, is projective over `Λ[G]`, for any `Λ[G]`-module
structure in which `g` acts through the action of `G` on `B`. No projectivity of `A` over `Λ` is
needed. -/
theorem projective_tensorProduct_monoidAlgebra [CommRing Λ] [Algebra Λ A] [Algebra Λ B]
    [IsScalarTower Λ A B] [AddCommMonoid N] [Module A N] [Module Λ N] [IsScalarTower Λ A N]
    [Module.Projective Λ N] [Module (MonoidAlgebra Λ G) (B ⊗[A] N)]
    [IsScalarTower Λ (MonoidAlgebra Λ G) (B ⊗[A] N)]
    (h : ∀ (g : G) (b : B) (n : N), single g (1 : Λ) • (b ⊗ₜ[A] n) = (g • b) ⊗ₜ[A] n) :
    Module.Projective (MonoidAlgebra Λ G) (B ⊗[A] N) :=
  have := Fintype.ofFinite G
  have := projective G A B
  have := Module.Projective.tensorProduct_of_projective (R := Λ) (B := A) (M := N) B
  MonoidAlgebra.projective_of_sum_smul_eq_one (exists_sum_smul_eq_one G A B)
    (single_smul_smul_tmul h)

end Group

variable {G A B N Λ : Type*} [CommGroup G] [Finite G] [CommRing A] [CommRing B] [Algebra A B]
  [MulSemiringAction G B] [SMulCommClass G A B] [IsFiniteEtaleTorsor G A B]

/-- **Coefficient modules of a torsor under a commutative group are flat over the group algebra.**
Let `B` be a finite étale `G`-torsor over `A`, for a commutative group `G`, and `N` an `A`-module
which is flat over a ring `Λ` below `A`. Then `B ⊗[A] N`, on which `G` acts through `B`, is flat
over `Λ[G]`, for any `Λ[G]`-module structure in which `g` acts through the action of `G` on `B`.
No flatness of `A` over `Λ` is needed. -/
theorem flat_tensorProduct_monoidAlgebra [CommRing Λ] [Algebra Λ A] [Algebra Λ B]
    [IsScalarTower Λ A B] [AddCommMonoid N] [Module A N] [Module Λ N] [IsScalarTower Λ A N]
    [Module.Flat Λ N] [Module (MonoidAlgebra Λ G) (B ⊗[A] N)]
    [IsScalarTower Λ (MonoidAlgebra Λ G) (B ⊗[A] N)]
    (h : ∀ (g : G) (b : B) (n : N), single g (1 : Λ) • (b ⊗ₜ[A] n) = (g • b) ⊗ₜ[A] n) :
    Module.Flat (MonoidAlgebra Λ G) (B ⊗[A] N) :=
  have := Fintype.ofFinite G
  have := (‹IsFiniteEtaleTorsor G A B›).faithfullyFlat
  have := Module.Flat.tensorProduct_of_flat (R := Λ) (B := A) (M := N) B
  MonoidAlgebra.flat_of_sum_smul_eq_one (exists_sum_smul_eq_one G A B) (single_smul_smul_tmul h)

open scoped MonoidAlgebra in
/-- The deck representation on the pulled-back coefficient is flat over the group ring
when the coefficient is flat over the base ring. -/
theorem flat_asModule_tprod_trivial (R G A B N : Type*) [CommRing R] [CommGroup G] [Finite G]
    [CommRing A] [CommRing B] [Algebra A B] [Algebra R A] [Algebra R B] [IsScalarTower R A B]
    [MulSemiringAction G B] [SMulCommClass G A B] [IsFiniteEtaleTorsor G A B]
    [AddCommMonoid N] [Module A N] [Module R N] [IsScalarTower R A N] [Module.Flat R N] :
    Module.Flat R[G] (((Representation.ofDistribMulAction A G B).tprod
      (Representation.trivial A G N)).restrictScalars R).asModule := by
  let ρ := ((Representation.ofDistribMulAction A G B).tprod
    (Representation.trivial A G N)).restrictScalars R
  -- Read the group-ring action of the type synonym on the underlying tensor product
  -- to apply the flatness criterion for a specified action.
  let : Module R[G] (B ⊗[A] N) := inferInstanceAs (Module R[G] ρ.asModule)
  have : IsScalarTower R R[G] (B ⊗[A] N) := inferInstanceAs (IsScalarTower R R[G] ρ.asModule)
  refine flat_tensorProduct_monoidAlgebra (Λ := R) (G := G) (A := A) (B := B) (N := N) ?_
  intro g b x
  exact (ρ.single_smul 1 g (ρ.asModuleEquiv.symm (b ⊗ₜ[A] x))).trans (by
    simp [ρ]
    rfl)

/-- **Coefficient modules of a torsor under a commutative `p`-group are free over the group
algebra.** Let `B` be a finite étale `G`-torsor over `A`, for a finite commutative `p`-group `G`,
let `Λ` be an Artinian local ring in which `p` is not a unit, below `A`, and let `N` be an
`A`-module which is flat over `Λ`. Then `B ⊗[A] N`, on which `G` acts through `B`, is free over
`Λ[G]`, of arbitrary rank, for any `Λ[G]`-module structure in which `g` acts through the action of
`G` on `B`. For a discrete valuation ring `O` of residue characteristic `p` and `Λ = O ⧸ ϖⁿ` with
`n ≥ 1`, this applies to the reductions modulo `ϖⁿ` of the Čech modules of an étale Galois cover
once `B ⧸ ϖⁿ` is known to be a torsor over `A ⧸ ϖⁿ` and the reduction of `B ⊗[A] N` is identified
with `(B ⧸ ϖⁿ) ⊗[A ⧸ ϖⁿ] (N ⧸ ϖⁿ)`. -/
theorem free_tensorProduct_monoidAlgebra_of_isPGroup [CommRing Λ] [Algebra Λ A] [Algebra Λ B]
    [IsScalarTower Λ A B] [AddCommMonoid N] [Module A N] [Module Λ N] [IsScalarTower Λ A N]
    [Module.Flat Λ N] [Module (MonoidAlgebra Λ G) (B ⊗[A] N)]
    [IsScalarTower Λ (MonoidAlgebra Λ G) (B ⊗[A] N)] [IsLocalRing Λ] [IsArtinianRing Λ] {p : ℕ}
    [Fact p.Prime] (hp : ¬IsUnit (p : Λ)) (hG : IsPGroup p G)
    (h : ∀ (g : G) (b : B) (n : N), single g (1 : Λ) • (b ⊗ₜ[A] n) = (g • b) ⊗ₜ[A] n) :
    Module.Free (MonoidAlgebra Λ G) (B ⊗[A] N) :=
  have := Fintype.ofFinite G
  have := (‹IsFiniteEtaleTorsor G A B›).faithfullyFlat
  have := Module.Flat.tensorProduct_of_flat (R := Λ) (B := A) (M := N) B
  MonoidAlgebra.free_of_sum_smul_eq_one_of_isPGroup hp hG (exists_sum_smul_eq_one G A B)
    (single_smul_smul_tmul h)

end Coefficients

end TauCeti.Algebra.IsFiniteEtaleTorsor
