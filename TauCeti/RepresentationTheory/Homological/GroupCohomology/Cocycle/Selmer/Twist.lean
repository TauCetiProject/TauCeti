/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.Selmer.System
public import TauCeti.RepresentationTheory.MulDefectTwist

/-!
# Cocycles for twists by maps that are multiplicative only modulo an ideal

Let `G` be a group, `R` a commutative ring, `A` an `R`-algebra, `ρ : G →* A` and `ψ : G → R` a
map that need not be multiplicative, with multiplicativity defect ideal
`𝔡 = (ψ(g)ψ(h) - ψ(gh) : g, h ∈ G)` (`TauCeti.mulDefectIdeal ψ`). Let `V` be an `A`-module and
`z : G → V` a map with `z(gh) = z(g) + ψ(g)ρ(g) z(h)`. Computing `z(ghk)` as `z((gh)k)` and as
`z(g(hk))` gives `(ψ(g)ψ(h) - ψ(gh)) ρ(gh) z(k) = 0`, and `ρ(gh)` is invertible, so every value of
`z` is killed by `𝔡` (`TauCeti.apply_mem_torsionBySet_mulDefectIdeal`). So for matrices
`ρ : G →* Mₙ(R)` the Selmer module of the cocycles `G → Mⁿ` for the twist is that of the
cocycles `G → Bⁿ`, for `B` the submodule of the `R`-module `M` killed by `𝔡`
(`TauCeti.cocycleSelmerModuleTwistEquiv`); on `Bⁿ` the twist is the representation
`TauCeti.twistRepresentationPi`.

The main example is the specialisation `ψ_x(g) = ∏_j (1 + x_j)^(h_j(g))` of the polynomial twist
`TauCeti.polynomialTwist` at a point `x`, with `M = O'/(e(a))`: if the `h_j` are constant along
the cosets of a subgroup `N` and `ρ` is constant modulo `a` along them, the twist acts on `Mⁿ`
through `G/N` (`TauCeti.smul_polynomialTwist_mul_eq`). If moreover `ρ` is a homomorphism and every
`h_j(1) = 0`, then `N` acts trivially; when `N` is open, the representation on `Bⁿ` is therefore
smooth (`TauCeti.isSmooth_twistRepresentationPi`).

## Main definitions

* `TauCeti.cocycleSelmerModuleTwistEquiv`: the Selmer modules of the twist with coefficients `Bⁿ`
  and `Mⁿ` are isomorphic.

## Main results

* `TauCeti.apply_mem_torsionBySet_mulDefectIdeal`: the values of a cocycle for the twist are killed
  by the defect ideal.
* `TauCeti.apply_apply_mem_torsionBySet_mulDefectIdeal`: the same for matrices, coordinatewise.
* `TauCeti.smul_polynomialTwist_mul_eq`: the specialised polynomial twist acts on `(O'/(e(a)))ⁿ`
  through `G/N`.

## References

* B. Mazur and K. Rubin, *Organizing the arithmetic of elliptic curves*, Adv. Math. 198 (2005),
  504–546, and J. Nekovář, *Selmer complexes*, Astérisque 310 (2006), §6.1 and Theorem 7.8.6:
  Selmer modules presented by a matrix, the setting in which these statements are used; they do
  not treat the defect ideal itself.
* The formal proof of the one-matrix presentation of these Selmer modules,
  `New.Selmer.exists_matrix_selmerAtPoint_equiv` in the file
  `New/Congruences/Selmer/OneSystem.lean` of the folder `grh` of
  https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207.
-/

public section

noncomputable section

open Submodule
open scoped Matrix.Module

namespace TauCeti

section Twist

variable {G R A : Type*} [CommRing R] [Semiring A] [Algebra R A] [Group G]

/-- **Cocycles for a twist take values killed by the defect ideal.** Let `ρ : G →* A` and
`ψ : G → R`. If `z : G → V` satisfies `z(gh) = z(g) + ψ(g)ρ(g) z(h)` for all `g, h`, then every
value `z(k)` is killed by the defect ideal of `ψ`. -/
theorem apply_mem_torsionBySet_mulDefectIdeal {V : Type*} [AddCommGroup V] [Module A V]
    [Module R V] [IsScalarTower R A V] {ψ : G → R} {ρ : G →* A} {z : G → V}
    (hz : ∀ g h, z (g * h) = z g + (ψ g • ρ g) • z h) (k : G) :
    z k ∈ torsionBySet R V (mulDefectIdeal ψ) := by
  refine mem_torsionBySet_mulDefectIdeal_iff.2 fun g h ↦ ?_
  -- `z(ghk)` computed as `z((gh)k)` and as `z(g(hk))`.
  have key := hz g (h * k)
  rw [← mul_assoc, hz, hz g h, hz h k, smul_add, add_assoc, add_right_inj, add_right_inj] at key
  -- `key : ψ(gh) ρ(gh) z(k) = ψ(g)ρ(g) (ψ(h)ρ(h) z(k))`, and `ψ(g)ρ(g)ψ(h)ρ(h) = ψ(g)ψ(h)ρ(gh)`.
  have key' : (ψ g * ψ h) • ρ (g * h) • z k = ψ (g * h) • ρ (g * h) • z k := by
    rw [← smul_assoc (ψ (g * h)), key]
    simp only [smul_assoc, mul_smul, map_mul, smul_comm (ρ g) (ψ h)]
  -- Apply `ρ((gh)⁻¹)` to both sides.
  have hinv (r : R) : ρ (g * h)⁻¹ • r • ρ (g * h) • z k = r • z k := by
    rw [smul_comm, ← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
  rw [← hinv, key', hinv]

end Twist

section Matrix

variable {G R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {n : Type*} [Fintype n] [DecidableEq n] [Group G]

/-- **Cocycles for a twisted matrix representation take values in `Bⁿ`.** For `ρ : G →* Mₙ(R)`
and `ψ : G → R`, if `z : G → Mⁿ` satisfies `z(gh) = z(g) + ψ(g)ρ(g) z(h)`, then every coordinate
of every value of `z` is killed by the defect ideal of `ψ`. -/
theorem apply_apply_mem_torsionBySet_mulDefectIdeal {ψ : G → R} {ρ : G →* Matrix n n R}
    {z : G → n → M} (hz : ∀ g h, z (g * h) = z g + (ψ g • ρ g) • z h) (k : G) (p : n) :
    z k p ∈ torsionBySet R M (mulDefectIdeal ψ) :=
  mem_torsionBySet_mulDefectIdeal_iff.2 fun g h ↦
    congr_fun (mem_torsionBySet_mulDefectIdeal_iff.1
      (apply_mem_torsionBySet_mulDefectIdeal hz k) g h) p

variable [TopologicalSpace G]

/-- Composition with the inclusion `Bⁿ → Mⁿ` is bijective on the Selmer modules of the twist. -/
private theorem bijective_cocycleSelmerModuleMap_twist (ψ : G → R) (ρ : G →* Matrix n n R)
    (X : Set G) (L : Set (G →₀ Matrix n n R)) :
    Function.Bijective (cocycleSelmerModuleMap R (fun g ↦ ψ g • ρ g) X L
      ((torsionBySet R M (mulDefectIdeal ψ)).subtype.mapMatrixModule n)) := by
  have hinj := LinearMap.mapMatrixModule_injective (ι := n)
    (torsionBySet R M (mulDefectIdeal ψ)).injective_subtype
  refine ⟨cocycleSelmerModuleMap_injective R hinj, fun c ↦ ⟨⟨fun g p ↦
    ⟨_, apply_apply_mem_torsionBySet_mulDefectIdeal
      (apply_mul_of_mem_cocycleSelmerModule c.property) g p⟩,
    (comp_mem_cocycleSelmerModule_iff hinj).1 c.property⟩, Subtype.ext ?_⟩⟩
  -- composing with `Bⁿ → Mⁿ` forgets the membership proofs, giving back `c`
  ext
  simp

/-- **Selmer modules of a twist.** For `ρ : G →* Mₙ(R)` and `ψ : G → R`, composition with the
inclusion `Bⁿ → Mⁿ`, `B` the submodule of `M` killed by the defect ideal of `ψ`, is an isomorphism
from the Selmer module of the cocycles `G → Bⁿ` for `g ↦ ψ(g)ρ(g)` vanishing on `X` and obeying `L`
onto that of the cocycles `G → Mⁿ`: every cocycle with values in `Mⁿ` takes values in `Bⁿ`. When
`ψ(1) = 1`, the matrices `ψ(g)ρ(g)` act on `Bⁿ` as `TauCeti.twistRepresentationPi` does. -/
def cocycleSelmerModuleTwistEquiv (ψ : G → R) (ρ : G →* Matrix n n R) (X : Set G)
    (L : Set (G →₀ Matrix n n R)) :
    cocycleSelmerModule R (n → torsionBySet R M (mulDefectIdeal ψ)) (fun g ↦ ψ g • ρ g) X L ≃ₗ[R]
      cocycleSelmerModule R (n → M) (fun g ↦ ψ g • ρ g) X L :=
  LinearEquiv.ofBijective _ (bijective_cocycleSelmerModuleMap_twist ψ ρ X L)

/-- The isomorphism composes a cocycle with the inclusion `Bⁿ → Mⁿ`. -/
@[simp]
theorem coe_cocycleSelmerModuleTwistEquiv_apply (ψ : G → R) (ρ : G →* Matrix n n R) (X : Set G)
    (L : Set (G →₀ Matrix n n R))
    (c : cocycleSelmerModule R (n → torsionBySet R M (mulDefectIdeal ψ)) (fun g ↦ ψ g • ρ g) X L)
    (g : G) (p : n) :
    (cocycleSelmerModuleTwistEquiv ψ ρ X L c : G → n → M) g p =
      ((c : G → n → torsionBySet R M (mulDefectIdeal ψ)) g p : M) := by
  rw [cocycleSelmerModuleTwistEquiv, LinearEquiv.ofBijective_apply]
  exact congr_fun (congr_fun (coe_cocycleSelmerModuleMap_apply R c) g) p

/-- The inverse isomorphism reads a cocycle with values in `Mⁿ` as one with values in `Bⁿ`. -/
@[simp]
theorem coe_cocycleSelmerModuleTwistEquiv_symm_apply (ψ : G → R) (ρ : G →* Matrix n n R)
    (X : Set G) (L : Set (G →₀ Matrix n n R))
    (c : cocycleSelmerModule R (n → M) (fun g ↦ ψ g • ρ g) X L) (g : G) (p : n) :
    (((cocycleSelmerModuleTwistEquiv ψ ρ X L).symm c :
      G → n → torsionBySet R M (mulDefectIdeal ψ)) g p : M) = (c : G → n → M) g p := by
  rw [← coe_cocycleSelmerModuleTwistEquiv_apply, LinearEquiv.apply_symm_apply]

end Matrix

section PolynomialTwist

variable {G O O' : Type*} [Group G] [CommRing O] [CommRing O'] {σ : Type*} [Fintype σ] {q : ℕ}
  {n : Type*} [Fintype n] [DecidableEq n]

/-- **The specialised polynomial twist acts through `G/N`.** If the `h_j : G → ℤ/q` are constant
along the cosets of `N` and `ρ : G → Mₙ(O)` is constant modulo `a` along them, then for every
`e : O → O'` and `x ∈ O'^σ` the matrices `ψ_x(g) e(ρ(g))`, where `ψ_x(g)` is the polynomial twist
`TauCeti.polynomialTwist h g` evaluated at `x` (that is `∏_j (1 + x_j)^(h_j(g))`,
`TauCeti.eval₂_polynomialTwist`), act on `(O'/(e(a)))ⁿ` through `G/N`. -/
theorem smul_polynomialTwist_mul_eq {N : Subgroup G} {ρ : G → Matrix n n O} {h : σ → G → ZMod q}
    {a : O} (hh : ∀ j g, ∀ m ∈ N, h j (g * m) = h j g)
    (hρ : ∀ g, ∀ m ∈ N, ∀ p s, a ∣ ρ (g * m) p s - ρ g p s) (e : O →+* O') (x : σ → O') (g : G)
    {m : G} (hm : m ∈ N) (v : n → O' ⧸ Ideal.span {e a}) :
    (MvPolynomial.eval₂ e x (polynomialTwist h (g * m)) • (ρ (g * m)).map e) • v =
      (MvPolynomial.eval₂ e x (polynomialTwist h g) • (ρ g).map e) • v := by
  rw [eval₂_polynomialTwist, eval₂_polynomialTwist, ← sub_eq_zero, ← sub_smul,
    ← mapMatrix_eval₂Hom_polynomialTwistMatrix,
    ← mapMatrix_eval₂Hom_polynomialTwistMatrix, ← map_sub]
  ext p
  rw [Matrix.Module.smul_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  obtain ⟨c, hc⟩ := C_dvd_polynomialTwistMatrix_mul_sub hh hρ g hm p s
  -- `e(a)` kills `O'/(e(a))`, and it divides the entry.
  have hv : e a • v s = 0 := by
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), zero_mul]
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, hc]
  simp [mul_comm (e a), mul_smul, hv]

end PolynomialTwist

end TauCeti
