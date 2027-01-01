/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GKModule.Irreducible.Basic
public import TauCeti.RepresentationTheory.GKModule.PiTensorProduct.Basic
import TauCeti.RepresentationTheory.GKModule.PiTensorProduct.Irreducible
import TauCeti.RepresentationTheory.GKModule.Schur

/-!
# Uniqueness of the factors of a tensor product of `(𝔤, K)`-modules

Let a pair `(L, K)` map onto a finite product of pairs `(𝔤 i, G i)`. If the tensor products of two
families of modules for the `(𝔤 i, G i)` are isomorphic and irreducible, then the factors at each
`i` are isomorphic. The field is arbitrary and no admissibility is needed.

For a reductive group over a number field the index set consists of the infinite places. So the
local components of an irreducible module at the infinite places do not depend on the chosen
factorization, up to isomorphism. The corresponding statement at the finite places is
`Representation.nonempty_equiv_localFactor`.

## Main statements

* `TauCeti.GKModule.ProductHom.exists_hom_bijective_of_tensor_hom_ne_zero`: a nonzero morphism of
  tensor products forces the irreducible factors at `j` to be isomorphic.
* `TauCeti.GKModule.ProductHom.exists_hom_bijective_of_isIrreducible_tensor`: the factors of an
  irreducible module are unique up to isomorphism.
* `TauCeti.GKModule.ProductHom.exists_tensor_hom_bijective_iff`: an irreducible tensor product is
  isomorphic to another tensor product exactly when their factors are isomorphic.

## References

* D. Flath, *Decomposition of representations into tensor products*, in *Automorphic forms,
  representations and L-functions*, Proc. Sympos. Pure Math. **33**, Part 1 (1979), 179–183.
-/

public section

noncomputable section

open Function TauCeti.PiTensorProduct
open scoped TensorProduct

namespace TauCeti.GKModule.ProductHom

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k K L : Type*} [Field k] [Monoid K] [LieRing L]
  [LieAlgebra k L] {G 𝔤 : ι → Type*} [∀ i, Monoid (G i)] [∀ i, LieRing (𝔤 i)]
  [∀ i, LieAlgebra k (𝔤 i)] {Ad : Representation k K L} {α : ∀ i, Representation k (G i) (𝔤 i)}
  (p : ProductHom Ad α)
  {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  [∀ i, LieRingModule (𝔤 i) (V i)] [∀ i, LieModule k (𝔤 i) (V i)]
  [Ad.IsLieAction] [∀ i, (α i).IsLieAction] {M : ∀ i, GKModule (α i) (V i)}
  {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
  [∀ i, LieRingModule (𝔤 i) (W i)] [∀ i, LieModule k (𝔤 i) (W i)]
  {N : ∀ i, GKModule (α i) (W i)}

/-- **The irreducible factors of a tensor product are unique.** If there is a nonzero morphism
between the tensor products of two families of modules, then their factors at `j` are isomorphic if
they are irreducible. Nothing is assumed about the other factors. -/
theorem exists_hom_bijective_of_tensor_hom_ne_zero (hc : Surjective p.compact)
    (hl : Surjective p.lie)
    (Φ : letI := p.lieRingModule V
      letI := p.lieModule V
      letI := p.lieRingModule W
      letI := p.lieModule W
      (p.tensor M).Hom (p.tensor N))
    (hΦ : Φ ≠ 0) {j : ι} (hM : (M j).IsIrreducible) (hN : (N j).IsIrreducible) :
    ∃ f : (M j).Hom (N j), Bijective f := by
  let := p.lieRingModule V
  let := p.lieModule V
  let := p.lieRingModule W
  let := p.lieModule W
  obtain ⟨v, hv⟩ : ∃ v, Φ (PiTensorProduct.tprod k v) ≠ 0 := by
    by_contra! h
    exact hΦ (Hom.piTensorProduct_ext fun v ↦ by rw [h, zero_apply])
  obtain ⟨φ, hφ⟩ := exists_contractExcept_ne_zero hv j
  let T := Φ.toLieModuleHom.toLinearMap
  have hT (x : ⨂[k] i, V i) : T x = Φ x := by
    rw [LieModuleHom.coe_toLinearMap, Hom.coe_toLieModuleHom]
  have hlie (Y : 𝔤 j) (w : V j) : factorMap T v φ j ⁅Y, w⁆ = ⁅Y, factorMap T v φ j w⁆ := by
    obtain ⟨X, hX⟩ := hl (Pi.single j Y)
    rw [← LieModule.toEnd_apply_apply k, ← LieModule.toEnd_apply_apply k]
    refine factorMap_apply_comm (fun x ↦ ?_) v φ w
    rw [← p.lie_of_lie_eq_single hX, ← p.lie_of_lie_eq_single hX, hT, hT, Φ.map_lie]
  have hρ (h : G j) (w : V j) :
      factorMap T v φ j ((M j).ρ h w) = (N j).ρ h (factorMap T v φ j w) := by
    obtain ⟨g, hg⟩ := hc (Pi.mulSingle j h)
    refine factorMap_apply_comm (fun x ↦ ?_) v φ w
    rw [← p.tensor_ρ_of_compact_eq_mulSingle M hg, ← p.tensor_ρ_of_compact_eq_mulSingle N hg,
      hT, hT, Φ.map_ρ_apply]
  let f : (M j).Hom (N j) :=
    { factorMap T v φ j with
      map_lie' := fun {Y w} ↦ hlie Y w
      map_ρ := fun h w ↦ by simpa using hρ h w }
  have hf : f (v j) ≠ 0 := by simpa [f, hT] using hφ
  exact ⟨f, hM.injective_of_ne_zero f hf, hN.surjective_of_ne_zero f hf⟩

/-- **Uniqueness of the factorization of an irreducible module.** If an irreducible module is
isomorphic to the tensor products of two families, then their factors at `j` are isomorphic. -/
theorem exists_hom_bijective_of_isIrreducible_tensor (hc : Surjective p.compact)
    (hl : Surjective p.lie)
    (hM : letI := p.lieRingModule V
      letI := p.lieModule V
      (p.tensor M).IsIrreducible)
    (Φ : letI := p.lieRingModule V
      letI := p.lieModule V
      letI := p.lieRingModule W
      letI := p.lieModule W
      (p.tensor M).Hom (p.tensor N))
    (hΦ : Bijective Φ) (j : ι) : ∃ f : (M j).Hom (N j), Bijective f := by
  let := p.lieRingModule V
  let := p.lieModule V
  let := p.lieRingModule W
  let := p.lieModule W
  have := hM.nontrivial
  have : Nontrivial (⨂[k] i, W i) := hΦ.1.nontrivial
  have hN : (p.tensor N).IsIrreducible := hM.of_surjective Φ hΦ.2
  obtain ⟨x, hx⟩ := exists_ne (0 : ⨂[k] i, V i)
  refine p.exists_hom_bijective_of_tensor_hom_ne_zero hc hl Φ (fun h ↦ hx (hΦ.1 ?_))
    (p.isIrreducible_of_tensor hM j) (p.isIrreducible_of_tensor hN j)
  rw [h, zero_apply, zero_apply]

/-- An irreducible tensor product is isomorphic to another tensor product exactly when their factors
are isomorphic. -/
theorem exists_tensor_hom_bijective_iff (hc : Surjective p.compact) (hl : Surjective p.lie)
    (hM : letI := p.lieRingModule V
      letI := p.lieModule V
      (p.tensor M).IsIrreducible) :
    letI := p.lieRingModule V
    letI := p.lieModule V
    letI := p.lieRingModule W
    letI := p.lieModule W
    (∃ Φ : (p.tensor M).Hom (p.tensor N), Bijective Φ) ↔
      ∀ i, ∃ f : (M i).Hom (N i), Bijective f := by
  refine ⟨fun ⟨Φ, hΦ⟩ ↦ p.exists_hom_bijective_of_isIrreducible_tensor hc hl hM Φ hΦ, fun h ↦ ?_⟩
  choose f hf using h
  exact ⟨p.tensorHom f, p.tensorHom_bijective hf⟩

end TauCeti.GKModule.ProductHom
