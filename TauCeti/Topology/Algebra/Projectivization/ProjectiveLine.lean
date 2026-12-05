/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Topology.Algebra.Projectivization

/-!
# Topological properties of the affine coordinates of `ℂℙ¹`

The complex projective line `ℂℙ¹ = ℙ ℂ (Fin 2 → ℂ)` is covered by the two standard affine
parametrizations `t ↦ [t : 1]` (`affineParam 1`) and `s ↦ [1 : s]` (`affineParam 0`), which are
open embeddings onto the standard affine opens `affineOpen 1` and `affineOpen 0`, related on their
overlap by `s = 1 / t` (`TauCeti.ProjectiveLine.affineParam_inv`).

Each coordinate misses only the origin `0` of the other coordinate, so every point of `ℂℙ¹` is
either `affineParam j 0` or `affineParam i t` for `i ≠ j`
(`TauCeti.ProjectiveLine.eq_affineParam_zero_or_exists_affineParam`). Consequently, continuity of a
map (or parameter family) on `ℂℙ¹` can be checked separately on `affineParam i` over `ℂ` and on
`affineParam j` over a ball around `0` (`TauCeti.ProjectiveLine.continuous_uncurry_of_affineParam`
and `TauCeti.ProjectiveLine.continuous_of_affineParam`).

## Main declarations

* `TauCeti.ProjectiveLine.affineParam`: the `i`-th affine parametrization `ℂ → ℙ ℂ (Fin 2 → ℂ)`.
* `TauCeti.ProjectiveLine.affineParam_inv`: the change of coordinates `s = 1 / t` on the overlap.
* `TauCeti.ProjectiveLine.isOpenEmbedding_affineParam`, `TauCeti.ProjectiveLine.range_affineParam`:
  each affine parametrization is an open embedding onto `affineOpen i`.
* `TauCeti.ProjectiveLine.continuous_uncurry_of_affineParam`,
  `TauCeti.ProjectiveLine.continuous_of_affineParam`: gluing continuity criteria along the two
  affine parametrizations.

## References

* P. Griffiths and J. Harris, *Principles of Algebraic Geometry*, Wiley, 1978, Chapter 0,
  Section 1 (projective space and its affine charts).
-/

public section

open Set Function Projectivization Topology
open scoped LinearAlgebra.Projectivization

namespace TauCeti

namespace ProjectiveLine

/-- The affine coordinate of the projective line on the open set where the `i`-th homogeneous
coordinate does not vanish: `t ↦ [t : 1]` for `i = 1` and `s ↦ [1 : s]` for `i = 0`. -/
noncomputable def affineParam (i : Fin 2) (t : ℂ) : ℙ ℂ (Fin 2 → ℂ) :=
  (affineChart (K := ℂ) (n := 1) i).symm fun _ ↦ t

theorem affineParam_eq_affineChart_symm (i : Fin 2) (t : ℂ) :
    affineParam i t = (affineChart (K := ℂ) (n := 1) i).symm fun _ ↦ t :=
  (rfl)

/-- The affine coordinate `i` in homogeneous coordinates: `[t : 1]` for `i = 1` and `[1 : t]` for
`i = 0`. -/
theorem affineParam_eq (i : Fin 2) (t : ℂ) :
    affineParam i t = mk ℂ (Fin.insertNth (α := fun _ ↦ ℂ) i 1 fun _ ↦ t)
      (Fin.insertNth_one_ne_zero i _) :=
  affineChart_symm_apply i _

/-- The two affine coordinates are related by `s = 1 / t` on their overlap. -/
theorem affineParam_inv {i j : Fin 2} (hij : i ≠ j) {t : ℂ} (ht : t ≠ 0) :
    affineParam i t = affineParam j t⁻¹ := by
  rw [affineParam_eq, affineParam_eq, mk_eq_mk_iff]
  refine ⟨Units.mk0 t ht, ?_⟩
  ext k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

/-- The affine coordinate `i` takes values in the affine open where the `i`-th homogeneous
coordinate does not vanish. -/
@[simp]
theorem affineParam_mem_affineOpen (i : Fin 2) (t : ℂ) :
    affineParam i t ∈ affineOpen (K := ℂ) i := by
  rw [← affineChart_source]
  exact (affineChart i).map_target (by simp [affineChart_target])

/-- The affine chart is a left inverse of the affine coordinate. -/
@[simp]
theorem affineChart_affineParam (i : Fin 2) (t : ℂ) :
    affineChart (K := ℂ) (n := 1) i (affineParam i t) = fun _ ↦ t :=
  (affineChart i).right_inv (by simp [affineChart_target])

/-- On its affine open, the affine coordinate is a left inverse of the affine chart. -/
@[simp]
theorem affineParam_affineChart {i : Fin 2} {x : ℙ ℂ (Fin 2 → ℂ)}
    (hx : x ∈ affineOpen (K := ℂ) i) :
    affineParam i (affineChart (K := ℂ) (n := 1) i x 0) = x := by
  have h' : (fun _ : Fin 1 ↦ affineChart (K := ℂ) (n := 1) i x 0) =
      affineChart (K := ℂ) (n := 1) i x :=
    funext fun k ↦ by fin_cases k; rfl
  rw [affineParam, h']
  exact (affineChart i).left_inv (by rwa [affineChart_source])

/-- For `i ≠ j`, the point `0` of the affine coordinate `j` lies outside the affine open `i`: it is
the one point of the projective line that the affine coordinate `i` misses. -/
theorem affineParam_zero_notMem_affineOpen {i j : Fin 2} (hij : i ≠ j) :
    affineParam j 0 ∉ affineOpen (K := ℂ) i := by
  rw [affineParam_eq, mk_mem_affineOpen_iff, not_not]
  fin_cases i <;> fin_cases j <;> simp_all

/-- Each affine parametrization of `ℂℙ¹` is injective. -/
theorem affineParam_injective (i : Fin 2) : Injective (affineParam i) := by
  intro t₁ t₂ h
  simpa using congrFun (congrArg (affineChart (K := ℂ) (n := 1) i) h) 0

/-- Each affine parametrization of `ℂℙ¹` is an open embedding. -/
theorem isOpenEmbedding_affineParam (i : Fin 2) : IsOpenEmbedding (affineParam i) :=
  (isOpenEmbedding_affineChart_symm (K := ℂ) (n := 1) i).comp
    (Homeomorph.funUnique (Fin 1) ℂ).symm.isOpenEmbedding

/-- Each affine parametrization of `ℂℙ¹` is continuous. -/
@[fun_prop]
theorem continuous_affineParam (i : Fin 2) : Continuous (affineParam i) :=
  (isOpenEmbedding_affineParam i).continuous

/-- For `i ≠ j`, every point in the image of `affineParam i` is distinct from `affineParam j 0`. -/
theorem affineParam_ne_affineParam_zero {i j : Fin 2} (hij : i ≠ j) (t : ℂ) :
    affineParam i t ≠ affineParam j 0 := by
  intro h
  exact affineParam_zero_notMem_affineOpen hij (h ▸ affineParam_mem_affineOpen i t)

/-- The range of `affineParam i` is the standard affine open `affineOpen i`. -/
theorem range_affineParam (i : Fin 2) : Set.range (affineParam i) = affineOpen (K := ℂ) i := by
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    exact affineParam_mem_affineOpen i t
  · intro hp
    exact ⟨affineChart (K := ℂ) (n := 1) i p 0, affineParam_affineChart hp⟩

/-- For `i ≠ j`, every point of `ℂℙ¹` is either `affineParam j 0` or `affineParam i t` for some
`t : ℂ`. -/
theorem eq_affineParam_zero_or_exists_affineParam {i j : Fin 2} (hij : i ≠ j)
    (p : ℙ ℂ (Fin 2 → ℂ)) :
    p = affineParam j 0 ∨ ∃ t, p = affineParam i t := by
  obtain ⟨k, hk⟩ := exists_mem_affineOpen p
  obtain rfl | rfl : k = i ∨ k = j := by omega
  · exact Or.inr ⟨_, (affineParam_affineChart hk).symm⟩
  · obtain h0 | hne := eq_or_ne (affineChart (K := ℂ) (n := 1) k p 0) 0
    · exact Or.inl ((affineParam_affineChart hk).symm.trans (congrArg (affineParam k) h0))
    · exact Or.inr ⟨(affineChart (K := ℂ) (n := 1) k p 0)⁻¹,
        (affineParam_affineChart hk).symm.trans (affineParam_inv hij.symm hne)⟩

private lemma continuousOn_prod_affineChart_zero {K : Type*} [TopologicalSpace K] (l : Fin 2) :
    ContinuousOn (fun q : K × ℙ ℂ (Fin 2 → ℂ) ↦ (q.1, affineChart (K := ℂ) (n := 1) l q.2 0))
      (univ ×ˢ affineOpen (K := ℂ) l) :=
  continuous_fst.continuousOn.prodMk
    ((continuousOn_affineChart_apply (K := ℂ) l 0).comp continuous_snd.continuousOn
      mapsTo_snd_prod)

/-- A family `K × ℂℙ¹ → Z` is jointly continuous if its restrictions along `affineParam i` on
`K × ℂ` and along `affineParam j` (`i ≠ j`) on `K × ball 0 r` (`r > 0`) are continuous. -/
theorem continuous_uncurry_of_affineParam {K Z : Type*} [TopologicalSpace K] [TopologicalSpace Z]
    {i j : Fin 2} (hij : i ≠ j) {f : K → ℙ ℂ (Fin 2 → ℂ) → Z}
    (hfi : Continuous fun q : K × ℂ ↦ f q.1 (affineParam i q.2))
    {r : ℝ} (hr : 0 < r)
    (hfj : ContinuousOn (fun q : K × ℂ ↦ f q.1 (affineParam j q.2))
      (univ ×ˢ Metric.ball 0 r)) :
    Continuous (Function.uncurry f) := by
  let U₁ : Set (K × ℙ ℂ (Fin 2 → ℂ)) := univ ×ˢ affineOpen (K := ℂ) i
  let U₀ : Set (K × ℙ ℂ (Fin 2 → ℂ)) := univ ×ˢ (affineParam j '' Metric.ball 0 r)
  have hU₁ : IsOpen U₁ := isOpen_univ.prod (isOpen_affineOpen i)
  have hU₀ : IsOpen U₀ := isOpen_univ.prod
    ((isOpenEmbedding_affineParam j).isOpenMap _ Metric.isOpen_ball)
  have hcover : U₁ ∪ U₀ = univ := eq_univ_of_forall fun ⟨k, p⟩ ↦ by
    rcases eq_affineParam_zero_or_exists_affineParam hij p with rfl | ⟨t, rfl⟩
    · exact Or.inr ⟨trivial, ⟨0, Metric.mem_ball_self hr, rfl⟩⟩
    · exact Or.inl ⟨trivial, affineParam_mem_affineOpen i t⟩
  rw [← continuousOn_univ, ← hcover]
  refine ContinuousOn.union_of_isOpen ?_ ?_ hU₁ hU₀
  · refine (hfi.continuousOn.comp (continuousOn_prod_affineChart_zero i)
      (mapsTo_univ _ _)).congr fun ⟨k, p⟩ hp ↦ ?_
    simp [affineParam_affineChart hp.2]
  · have hU₀_sub : U₀ ⊆ univ ×ˢ affineOpen (K := ℂ) j := prod_mono Subset.rfl (by
      rintro _ ⟨z, _, rfl⟩
      exact affineParam_mem_affineOpen j z)
    have hmaps : MapsTo (fun q : K × ℙ ℂ (Fin 2 → ℂ) ↦
        (q.1, affineChart (K := ℂ) (n := 1) j q.2 0)) U₀ (univ ×ˢ Metric.ball 0 r) := by
      rintro ⟨k, _⟩ ⟨_, z, hz, rfl⟩
      simpa using hz
    refine (hfj.comp ((continuousOn_prod_affineChart_zero j).mono hU₀_sub) hmaps).congr ?_
    rintro ⟨k, _⟩ ⟨_, z, _, rfl⟩
    simp

/-- A map `ℂℙ¹ → Z` is continuous if its compositions with `affineParam i` on `ℂ` and with
`affineParam j` (`i ≠ j`) on `ball 0 r` (`r > 0`) are continuous. -/
theorem continuous_of_affineParam {Z : Type*} [TopologicalSpace Z] {i j : Fin 2} (hij : i ≠ j)
    {f : ℙ ℂ (Fin 2 → ℂ) → Z} (hfi : Continuous fun t : ℂ ↦ f (affineParam i t))
    {r : ℝ} (hr : 0 < r)
    (hfj : ContinuousOn (fun z : ℂ ↦ f (affineParam j z)) (Metric.ball 0 r)) :
    Continuous f :=
  (continuous_uncurry_of_affineParam (K := Unit) hij (f := fun _ ↦ f)
    (hfi.comp continuous_snd) hr (hfj.comp continuous_snd.continuousOn fun _ h ↦ h.2)).comp
    ((continuous_const (y := ())).prodMk continuous_id)

end ProjectiveLine

end TauCeti
