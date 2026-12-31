/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Isocrystal.PhiNAlgebra.HorizontalLift

/-!
# Horizontal eigenvectors with values in a lattice

Let `S` be a `(φ, N)`-algebra over `(L, σ, c)`, let `ι : S → B` be a map of `L`-algebras, let `B` be
an algebra over a ring `A`, and let `Λ` be an `A`-submodule of `B ⊗[L] M`, where `M` is an
`L`-module with a semilinear Frobenius `φ_M` and a monodromy `N_M`. This file studies

`{x ∈ (S ⊗[L] M)^{N = 0, φ = a} | ι(x) ∈ Λ}`,

the kernel of `(S ⊗[L] M)^{N = 0, φ = a} → (B ⊗[L] M) ⧸ Λ`. For the embedding `B_st → B_dR` of
semistable periods, `A = B_dR⁺`, `a = 1` and a `B_dR⁺`-lattice `Λ`, this is Colmez and Nizioł's
`V_st(M, Λ)`, the global sections of the vector bundle on the Fargues–Fontaine curve obtained by
gluing `(B_st ⊗ M)^{N = 0, φ = 1}` to `Λ` at `∞`. For `B_st⁺`, `a = p ^ r` and the lattice `t ^ r Λ`
it is their bounded version `V_st^r(M, Λ)`.

Suppose that `S`, `A` and `B` are `ℚ`-algebras, that `N_M` is locally nilpotent and that
`N_M φ_M = c φ_M N_M`. Let `u ∈ S` satisfy `N u = -1` and `φ u = c u`, and suppose that `ι u` comes
from `A`, as for the logarithm in `B_st`, whose image in `B_dR` lies in `B_dR⁺`. If `Λ` is stable
under `N_M`, then
`exp(u N_M)` identifies this module with the one for the zero monodromy on `M`. The standard lattice
`TauCeti.standardLattice`, spanned by the vectors `1 ⊗ m`, is stable
(`LinearMap.baseChange_mem_standardLattice`).

## Main definitions

* `TauCeti.PhiNAlgebra.latticeSections`: the `E`-module of horizontal eigenvectors with image in
  `Λ`.
* `TauCeti.PhiNAlgebra.toLatticeQuotient`: the map from the horizontal eigenspace to
  `(B ⊗[L] M) ⧸ Λ`.
* `TauCeti.PhiNAlgebra.latticeSectionsMap`: the map induced by an `L`-linear map commuting with the
  operators and carrying `Λ` into `Λ'`.
* `TauCeti.PhiNAlgebra.latticeSectionsEquiv`: removal of the monodromy, for a stable lattice.

## Main results

* `TauCeti.PhiNAlgebra.map_subtype_ker_toLatticeQuotient`: `latticeSections` is the kernel of
  `toLatticeQuotient`.
* `TauCeti.PhiNAlgebra.latticeSectionsMap_id`, `TauCeti.PhiNAlgebra.latticeSectionsMap_comp`:
  functoriality.
* `TauCeti.PhiNAlgebra.horizontalLift_mem_latticeSections_iff`: `exp(u N_M)` preserves the
  condition defined by a stable lattice.

## References

* P. Colmez and W. Nizioł, *On the cohomology of p-adic analytic spaces, II: The
  `C_st`-conjecture*, Duke Math. J. 174 (2025), §§5.3–5.4.
-/

public section

open TensorProduct

namespace TauCeti

namespace PhiNAlgebra

variable {E L : Type*} [CommRing E] [CommRing L] [Algebra E L] {σ : L ≃ₐ[E] L} {c : L}
  {S A B : Type*} [CommRing S] [Algebra L S] [Algebra E S] [IsScalarTower E L S]
  [CommRing A] [CommRing B] [Algebra A B] [Algebra L B] [Algebra E A] [Algebra E B]
  [IsScalarTower E A B] [IsScalarTower E L B] (P : PhiNAlgebra σ c S) (ι : S →ₐ[L] B)
  {M M' M'' : Type*} [AddCommGroup M] [Module L M] [AddCommGroup M'] [Module L M']
  [AddCommGroup M''] [Module L M'']
  (Φ : M →ₛₗ[(σ : L →+* L)] M) (N : Module.End L M)
  {Φ' : M' →ₛₗ[(σ : L →+* L)] M'} {N' : Module.End L M'}
  {Φ'' : M'' →ₛₗ[(σ : L →+* L)] M''} {N'' : Module.End L M''} (a : L) (Λ : Submodule A (B ⊗[L] M))

variable (E) in
/-- The `E`-module of vectors `x ∈ (S ⊗[L] M)^{N = 0, φ = a}` whose image under `ι : S → B` lies in
the `A`-submodule `Λ` of `B ⊗[L] M`. For `B_st → B_dR`, `a = 1` and a `B_dR⁺`-lattice `Λ` this is
`V_st(M, Λ)`. -/
def latticeSections : Submodule E (S ⊗[L] M) :=
  (P.horizontalEigenspace E Φ N a).restrictScalars E ⊓
    (Λ.restrictScalars E).comap ((ι.toLinearMap.rTensor M).restrictScalars E)

variable {Φ N a Λ}

@[simp]
theorem mem_latticeSections_iff {x : S ⊗[L] M} :
    x ∈ P.latticeSections E ι Φ N a Λ ↔
      x ∈ P.horizontalEigenspace E Φ N a ∧ ι.toLinearMap.rTensor M x ∈ Λ := Iff.rfl

variable (E Φ N a Λ) in
/-- The map `(S ⊗[L] M)^{N = 0, φ = a} → (B ⊗[L] M) ⧸ Λ` induced by `ι : S → B`. -/
def toLatticeQuotient : P.horizontalEigenspace E Φ N a →ₗ[E] (B ⊗[L] M) ⧸ Λ :=
  (Λ.mkQ.restrictScalars E) ∘ₗ ((ι.toLinearMap.rTensor M).restrictScalars E) ∘ₗ
    (P.horizontalEigenspace E Φ N a).subtype.restrictScalars E

@[simp]
theorem toLatticeQuotient_apply (x : P.horizontalEigenspace E Φ N a) :
    P.toLatticeQuotient E ι Φ N a Λ x = Submodule.Quotient.mk (ι.toLinearMap.rTensor M x) := (rfl)

/-- `latticeSections` is the kernel of `(S ⊗[L] M)^{N = 0, φ = a} → (B ⊗[L] M) ⧸ Λ`. -/
theorem map_subtype_ker_toLatticeQuotient :
    (LinearMap.ker (P.toLatticeQuotient E ι Φ N a Λ)).map
        ((P.horizontalEigenspace E Φ N a).subtype.restrictScalars E) =
      P.latticeSections E ι Φ N a Λ := by
  ext x
  simp [Submodule.Quotient.mk_eq_zero, and_comm]

/-- The scalar extension of a map commuting with the operators and carrying `Λ` into `Λ'` carries
the horizontal eigenvectors with image in `Λ` to those with image in `Λ'`. -/
theorem baseChange_mem_latticeSections {f : M →ₗ[L] M'} (hΦ : ∀ m, f (Φ m) = Φ' (f m))
    (hN : ∀ m, f (N m) = N' (f m)) {Λ' : Submodule A (B ⊗[L] M')}
    (hΛ : ∀ y ∈ Λ, f.baseChange B y ∈ Λ') {x : S ⊗[L] M}
    (hx : x ∈ P.latticeSections E ι Φ N a Λ) :
    f.baseChange S x ∈ P.latticeSections E ι Φ' N' a Λ' := by
  rw [mem_latticeSections_iff, LinearMap.rTensor_baseChange]
  exact ⟨P.baseChange_mem_horizontalEigenspace hΦ hN hx.1, hΛ _ hx.2⟩

variable (E a) in
/-- The map of horizontal eigenvectors with values in lattices induced by a linear map commuting
with the operators and carrying `Λ` into `Λ'`. -/
noncomputable def latticeSectionsMap (f : M →ₗ[L] M') (hΦ : ∀ m, f (Φ m) = Φ' (f m))
    (hN : ∀ m, f (N m) = N' (f m)) {Λ' : Submodule A (B ⊗[L] M')}
    (hΛ : ∀ y ∈ Λ, f.baseChange B y ∈ Λ') :
    P.latticeSections E ι Φ N a Λ →ₗ[E] P.latticeSections E ι Φ' N' a Λ' :=
  ((f.baseChange S).restrictScalars E).restrict fun _ ↦ P.baseChange_mem_latticeSections ι hΦ hN hΛ

@[simp]
theorem coe_latticeSectionsMap_apply {f : M →ₗ[L] M'} (hΦ : ∀ m, f (Φ m) = Φ' (f m))
    (hN : ∀ m, f (N m) = N' (f m)) {Λ' : Submodule A (B ⊗[L] M')}
    (hΛ : ∀ y ∈ Λ, f.baseChange B y ∈ Λ') (x : P.latticeSections E ι Φ N a Λ) :
    (P.latticeSectionsMap E ι a f hΦ hN hΛ x : S ⊗[L] M') = f.baseChange S x := (rfl)

@[simp]
theorem latticeSectionsMap_id :
    P.latticeSectionsMap E ι a (Φ := Φ) (N := N) (Λ := Λ) LinearMap.id (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun _ hy ↦ by simpa using hy) = LinearMap.id := by
  ext x
  simp

theorem latticeSectionsMap_comp {f : M →ₗ[L] M'} {g : M' →ₗ[L] M''}
    (hfΦ : ∀ m, f (Φ m) = Φ' (f m)) (hfN : ∀ m, f (N m) = N' (f m))
    (hgΦ : ∀ m, g (Φ' m) = Φ'' (g m)) (hgN : ∀ m, g (N' m) = N'' (g m))
    {Λ' : Submodule A (B ⊗[L] M')} {Λ'' : Submodule A (B ⊗[L] M'')}
    (hfΛ : ∀ y ∈ Λ, f.baseChange B y ∈ Λ') (hgΛ : ∀ y ∈ Λ', g.baseChange B y ∈ Λ'') :
    P.latticeSectionsMap E ι a (g ∘ₗ f) (fun m ↦ by simp [hfΦ, hgΦ])
        (fun m ↦ by simp [hfN, hgN])
        (fun y hy ↦ by simpa [LinearMap.baseChange_comp] using hgΛ _ (hfΛ y hy)) =
      P.latticeSectionsMap E ι a g hgΦ hgN hgΛ ∘ₗ P.latticeSectionsMap E ι a f hfΦ hfN hfΛ := by
  ext x
  simp [LinearMap.baseChange_comp]

section HorizontalLift

variable [Algebra ℚ A] [Algebra ℚ B] [Algebra ℚ S] {u : S} {ℓ : A}

/-- **The horizontal lift and lattices.** Let `S`, `A` and `B` be `ℚ`-algebras, let `N_M` be locally
nilpotent with `N_M φ_M = c φ_M N_M`, let `N u = -1` and `φ u = c u`, and let `ι u` be the image of
`ℓ ∈ A`. If `Λ` is stable under `N_M`, then `exp(u N_M) x` is a horizontal eigenvector for
`(φ_M, N_M)` with image in `Λ` exactly when `x` is one for `(φ_M, 0)`. -/
theorem horizontalLift_mem_latticeSections_iff (hN : ∀ m, ∃ n, (N ^ n) m = 0)
    (hu : P.monodromy u = -1) (hu' : P.frobenius u = c • u) (hℓ : ι u = algebraMap A B ℓ)
    (hΦ : ∀ m, N (Φ m) = c • Φ (N m)) (hΛ : ∀ y ∈ Λ, N.baseChange B y ∈ Λ) {x : S ⊗[L] M} :
    horizontalLift u hN x ∈ P.latticeSections E ι Φ N a Λ ↔
      x ∈ P.latticeSections E ι Φ 0 a Λ := by
  rw [mem_latticeSections_iff, mem_latticeSections_iff,
    P.horizontalLift_mem_horizontalEigenspace_iff hN hu hu' hΦ, ι.rTensor_horizontalLift, hℓ,
    horizontalLift_algebraMap_mem_iff hΛ]

variable (E a) in
/-- **Removal of the monodromy.** Under the hypotheses of
`TauCeti.PhiNAlgebra.horizontalLift_mem_latticeSections_iff`, the map `exp(u N_M)` is an isomorphism
from the horizontal eigenvectors with image in `Λ` for the zero monodromy on `M` to those for
`N_M`. -/
noncomputable def latticeSectionsEquiv (hN : ∀ m, ∃ n, (N ^ n) m = 0)
    (hu : P.monodromy u = -1) (hu' : P.frobenius u = c • u) (hℓ : ι u = algebraMap A B ℓ)
    (hΦ : ∀ m, N (Φ m) = c • Φ (N m)) (hΛ : ∀ y ∈ Λ, N.baseChange B y ∈ Λ) :
    P.latticeSections E ι Φ 0 a Λ ≃ₗ[E] P.latticeSections E ι Φ N a Λ :=
  ((horizontalLift u hN).restrictScalars E).ofSubmodules _ _ <| by
    ext x
    obtain ⟨y, rfl⟩ := (horizontalLift u hN).surjective x
    rw [P.horizontalLift_mem_latticeSections_iff ι hN hu hu' hℓ hΦ hΛ]
    simp [-mem_latticeSections_iff, Submodule.mem_map]

@[simp]
theorem coe_latticeSectionsEquiv_apply (hN : ∀ m, ∃ n, (N ^ n) m = 0)
    (hu : P.monodromy u = -1) (hu' : P.frobenius u = c • u) (hℓ : ι u = algebraMap A B ℓ)
    (hΦ : ∀ m, N (Φ m) = c • Φ (N m)) (hΛ : ∀ y ∈ Λ, N.baseChange B y ∈ Λ)
    (x : P.latticeSections E ι Φ 0 a Λ) :
    (P.latticeSectionsEquiv E ι a hN hu hu' hℓ hΦ hΛ x : S ⊗[L] M) = horizontalLift u hN x := (rfl)

/-- The inverse of `latticeSectionsEquiv` is `exp(-u N_M)`. -/
@[simp]
theorem coe_latticeSectionsEquiv_symm_apply (hN : ∀ m, ∃ n, (N ^ n) m = 0)
    (hu : P.monodromy u = -1) (hu' : P.frobenius u = c • u) (hℓ : ι u = algebraMap A B ℓ)
    (hΦ : ∀ m, N (Φ m) = c • Φ (N m)) (hΛ : ∀ y ∈ Λ, N.baseChange B y ∈ Λ)
    (x : P.latticeSections E ι Φ N a Λ) :
    ((P.latticeSectionsEquiv E ι a hN hu hu' hℓ hΦ hΛ).symm x : S ⊗[L] M) =
      horizontalLift (-u) hN x := by
  obtain ⟨y, rfl⟩ := (P.latticeSectionsEquiv E ι a hN hu hu' hℓ hΦ hΛ).surjective x
  simp [← horizontalLift_symm]

end HorizontalLift

end PhiNAlgebra

end TauCeti
