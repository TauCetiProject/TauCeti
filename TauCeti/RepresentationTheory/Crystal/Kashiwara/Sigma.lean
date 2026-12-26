/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Crystal.Kashiwara.Seminormal

/-!
# Direct sums of Kashiwara crystals

The direct sum of a family of crystals over a Cartan datum is the disjoint union of the underlying
types, on which the root operators act within each summand. It is the coproduct for morphisms of
crystals, and also for strict morphisms. The corresponding construction for normal crystals over a
root datum is `TauCeti.NormalCrystal.sigma`, whose form this file follows.

## Main definitions

* `TauCeti.KashiwaraCrystal.sigma`: the direct sum of a family of crystals.
* `TauCeti.KashiwaraCrystal.Hom.sigmaMk`: the inclusions of the summands, which are strict
  embeddings.
* `TauCeti.KashiwaraCrystal.Hom.sigmaElim`: the morphism out of the sum induced by morphisms out of
  the summands.

## Main results

* `TauCeti.KashiwaraCrystal.Hom.sigmaElim_comp_sigmaMk`, `TauCeti.KashiwaraCrystal.Hom.sigma_ext`:
  the universal property of the direct sum.
* `TauCeti.KashiwaraCrystal.IsSeminormal.sigma`: a direct sum of seminormal crystals is seminormal.

## References

* M. Kashiwara, *On crystal bases*, CMS Conf. Proc. 16 (1995), §7.
-/

public section

namespace TauCeti

namespace KashiwaraCrystal

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CartanDatum ι X Y}
  {κ : Type*} {B : κ → Type*} (c : ∀ k, KashiwaraCrystal D (B k))

/-- The **direct sum** of a family of crystals: the disjoint union of the underlying types, on which
the root operators act within each summand. -/
def sigma : KashiwaraCrystal D (Σ k, B k) where
  wt x := (c x.1).wt x.2
  e i x := ((c x.1).e i x.2).map (Sigma.mk x.1)
  f i x := ((c x.1).f i x.2).map (Sigma.mk x.1)
  ε i x := (c x.1).ε i x.2
  φ i x := (c x.1).φ i x.2
  φ_eq_ε_add i x := (c x.1).φ_eq_ε_add i x.2
  f_eq_some_iff {i x y} := by
    obtain ⟨k, x⟩ := x
    obtain ⟨l, y⟩ := y
    simp only [Option.map_eq_some_iff]
    constructor
    · rintro ⟨z, hz, h⟩
      cases h
      exact ⟨x, (c _).f_eq_some_iff.1 hz, rfl⟩
    · rintro ⟨z, hz, h⟩
      cases h
      exact ⟨y, (c _).f_eq_some_iff.2 hz, rfl⟩
  wt_of_e_eq_some {i x y} h := by
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 h
    exact (c x.1).wt_of_e_eq_some hz
  ε_of_e_eq_some {i x y} h := by
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 h
    exact (c x.1).ε_of_e_eq_some hz
  e_eq_none_of_ε_eq_bot h := by simp [(c _).e_eq_none_of_ε_eq_bot h]

variable (i : ι) (x : Σ k, B k)

@[simp] theorem sigma_wt : (sigma c).wt x = (c x.1).wt x.2 := (rfl)

@[simp] theorem sigma_e : (sigma c).e i x = ((c x.1).e i x.2).map (Sigma.mk x.1) := (rfl)

@[simp] theorem sigma_f : (sigma c).f i x = ((c x.1).f i x.2).map (Sigma.mk x.1) := (rfl)

@[simp] theorem sigma_ε : (sigma c).ε i x = (c x.1).ε i x.2 := (rfl)

@[simp] theorem sigma_φ : (sigma c).φ i x = (c x.1).φ i x.2 := (rfl)

variable {c} in
/-- A direct sum of seminormal crystals is seminormal. -/
theorem IsSeminormal.sigma (hc : ∀ k, (c k).IsSeminormal) : (sigma c).IsSeminormal :=
  isSeminormal_iff.2 fun i x => by simpa using isSeminormal_iff.1 (hc x.1) i x.2

/-! ### The universal property -/

namespace Hom

/-- The inclusion of a summand into a direct sum. It is a strict embedding. -/
def sigmaMk (k : κ) : Hom (c k) (sigma c) where
  toFun x := some ⟨k, x⟩
  wt_of_toFun_eq_some h := by rw [← Option.some_injective _ h, sigma_wt]
  ε_of_toFun_eq_some h := by rw [← Option.some_injective _ h, sigma_ε]
  f_of_toFun_eq_some hf h h' := by
    rw [← Option.some_injective _ h, ← Option.some_injective _ h', sigma_f, hf, Option.map_some]

@[simp]
theorem sigmaMk_apply (k : κ) (x : B k) : sigmaMk c k x = some ⟨k, x⟩ := (rfl)

/-- The inclusion of a summand is strict. -/
theorem isStrict_sigmaMk (k : κ) : (sigmaMk c k).IsStrict where
  map_e i x := by
    rw [funext (sigmaMk_apply c k), Option.bind_some, sigma_e]
    exact Option.map_eq_bind.symm
  map_f i x := by
    rw [funext (sigmaMk_apply c k), Option.bind_some, sigma_f]
    exact Option.map_eq_bind.symm

/-- The inclusion of a summand is an embedding. -/
theorem isEmbedding_sigmaMk (k : κ) : (sigmaMk c k).IsEmbedding :=
  isEmbedding_iff.2 ⟨fun x => by simp, fun x y h => by simpa using h⟩

variable {c} {B' : Type*} {d : KashiwaraCrystal D B'}

/-- The morphism out of a direct sum induced by morphisms out of the summands. -/
def sigmaElim (ψ : ∀ k, Hom (c k) d) : Hom (sigma c) d where
  toFun x := ψ x.1 x.2
  wt_of_toFun_eq_some {x _} h := (ψ x.1).wt_of_apply_eq_some h
  ε_of_toFun_eq_some {_ x _} h := (ψ x.1).ε_of_apply_eq_some h
  f_of_toFun_eq_some {i x x' y y'} hf h h' := by
    rw [sigma_f, Option.map_eq_some_iff] at hf
    obtain ⟨z, hz, rfl⟩ := hf
    exact (ψ x.1).f_of_apply_eq_some hz h h'

@[simp]
theorem sigmaElim_apply (ψ : ∀ k, Hom (c k) d) (x : Σ k, B k) : sigmaElim ψ x = ψ x.1 x.2 := (rfl)

/-- The morphism induced by strict morphisms out of the summands is strict. -/
theorem IsStrict.sigmaElim {ψ : ∀ k, Hom (c k) d} (hψ : ∀ k, (ψ k).IsStrict) :
    (sigmaElim ψ).IsStrict where
  map_e i x := by
    rw [sigma_e, Option.bind_map, sigmaElim_apply, ← (hψ x.1).map_e]
    rfl
  map_f i x := by
    rw [sigma_f, Option.bind_map, sigmaElim_apply, ← (hψ x.1).map_f]
    rfl

/-- The restriction to the summand `k` of the morphism induced by the family `ψ` is `ψ k`. -/
@[simp]
theorem sigmaElim_comp_sigmaMk (ψ : ∀ k, Hom (c k) d) (k : κ) :
    (sigmaElim ψ).comp (sigmaMk c k) = ψ k :=
  ext fun x => by simp

/-- Morphisms out of a direct sum are determined by their restrictions to the summands. -/
theorem sigma_ext {ψ χ : Hom (sigma c) d}
    (h : ∀ k, ψ.comp (sigmaMk c k) = χ.comp (sigmaMk c k)) : ψ = χ :=
  ext fun ⟨k, x⟩ => by simpa using DFunLike.congr_fun (h k) x

end Hom

end KashiwaraCrystal

end TauCeti
