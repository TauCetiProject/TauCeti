/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.SerreFibration.Basic
public import TauCeti.Topology.Homotopy.SerreFibration.Section

/-!
# The exact homotopy sequence of a product projection

The projection `B × F → B` (`CartesianMonoidalCategory.fst B F`) is a Serre fibration
(`TauCeti.TopCat.mem_serreFibrations_fst`). Its fibre over `b` is `F`, through `(b, f) ↦ f`
(`TauCeti.TopCat.fstFiberHomeomorph`), and the fibre inclusion is the slice `f ↦ (b, f)`. This file
computes its exact homotopy sequence

`⋯ → π_{n+1}(B, b) → π_n(F, f) → π_n(B × F, (b, f)) → π_n(B, b) → ⋯`.

* **The boundary map vanishes.** The slice `b' ↦ (b', f)` is a section of the projection through
  `(b, f)`. Read through the boundary lifts of the exact sequence, a generalized loop `γ` of `B` at
  `b` has the boundary lift `(γ, f)`, which is at `(b, f)` on the bottom face and over the boundary
  of the cube, so its top face is the constant loop. Hence the boundary map
  `∂ : π_{n+1}(B, b) → π_n(F, f)` is trivial (`TauCeti.TopCat.fibrationBoundary_fst`, and
  `TauCeti.TopCat.fibrationBoundaryOfHomeomorph_fst` with the fibre read as `F`).
* **The sequence splits.** The slice `f' ↦ (b, f')` induces an injection
  `π_n(F, f) → π_n(B × F, (b, f))`, split by the second projection
  (`TauCeti.TopCat.injective_homotopyGroupMap_lift_const_id`), and the projection induces a
  surjection `π_n(B × F, (b, f)) → π_n(B, b)`, split by the slice `b' ↦ (b', f)`
  (`TauCeti.TopCat.surjective_homotopyGroupMap_fst`). By exactness of the fibration sequence, the
  image of the first is the kernel of the second
  (`TauCeti.TopCat.mem_range_homotopyGroupMap_lift_const_id_iff`). So the long exact sequence
  breaks into the split short exact sequences `π_n(F) ↪ π_n(B × F) ↠ π_n(B)`, of groups in
  positive degrees and of pointed sets in degree zero. They are the two coordinates of the
  product decomposition `HomotopyGroup.prodEquiv`.

The condition on the sides of the cube in a boundary lift is needed for the boundary map to land
in based classes. A lift of `γ` prescribed only on the bottom face `{0} × I^N` may move the point
of `F` along any path starting at `f`. If that path ends at a point `f' ≠ f`, the top face of the
lift sends the boundary of `I^N` to `(b, f')`, off the base point `(b, f)`, so it is not a
generalized loop at the base point (`TauCeti.TopCat.exists_lift_fst_apply_one_ne`).

## Main definitions

* `TauCeti.TopCat.fstFiberHomeomorph`: the fibre of `B × F → B` over `b` is `F`.

## Main results

* `TauCeti.TopCat.fibrationBoundary_fst`, `TauCeti.TopCat.fibrationBoundaryOfHomeomorph_fst`: the
  boundary maps of the projection are trivial.
* `TauCeti.TopCat.injective_homotopyGroupMap_lift_const_id`,
  `TauCeti.TopCat.surjective_homotopyGroupMap_fst`,
  `TauCeti.TopCat.mem_range_homotopyGroupMap_lift_const_id_iff`: the split short exact sequences
  `π_n(F) ↪ π_n(B × F) ↠ π_n(B)`.
* `TauCeti.TopCat.exists_lift_fst_apply_one_ne`: a lift prescribed only on the bottom face need
  not have a based top face.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Theorem 4.41 and its proof.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Set unitInterval
open scoped Topology Topology.Homotopy

universe u

namespace TauCeti.TopCat

variable {B F : TopCat.{u}} {N : Type*}

/-! ### The fibre of the projection

The carrier of `B ⊗ F` in `TopCat` is the product `B × F` (Mathlib's `TopCat.prodBinaryFan`), on
which `fst B F` and `snd B F` are the two coordinate projections and `lift g h` is `x ↦ (g x, h x)`.
The proofs below use this by `rfl` and through `Prod.ext` at the types `B` and `F`, as Mathlib's
`TopCat.tensor_apply` does.
-/

variable (F) in
/-- The fibre of the projection `B × F → B` over `b` is `F`, through `(b, f) ↦ f`, with inverse
the slice `f ↦ (b, f)`. -/
def fstFiberHomeomorph (b : B) : (fst B F).fiber b ≃ₜ F where
  toFun x := snd B F x.val
  invFun f := ⟨lift (TopCat.const b) (𝟙 F) f, rfl⟩
  left_inv x := Subtype.ext (Prod.ext (α := B) (β := F) x.property.symm rfl)
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp]
theorem fstFiberHomeomorph_apply (b : B) (x : (fst B F).fiber b) :
    fstFiberHomeomorph F b x = snd B F x.val :=
  (rfl)

@[simp]
theorem coe_fstFiberHomeomorph_symm_apply (b : B) (f : F) :
    ((fstFiberHomeomorph F b).symm f).val = lift (TopCat.const b) (𝟙 F) f :=
  (rfl)

/-! ### The boundary map -/

/-- **The boundary maps of a product projection vanish.** The slice `b' ↦ (b', f)` through the
point `e = (b, f)` of the fibre is a section of the projection, so every class of `π_{n+1}(B, b)`
comes from `B × F` and has trivial boundary. -/
theorem fibrationBoundary_fst [Finite N] {b : B} (e : (fst B F).fiber b)
    (a : HomotopyGroup (Option N) B b) :
    fibrationBoundary mem_serreFibrations_fst e a =
      (⟦GenLoop.const⟧ : HomotopyGroup N ((fst B F).fiber b) e) :=
  fibrationBoundary_eq_of_section mem_serreFibrations_fst
    (s := lift (𝟙 B) (TopCat.const (snd B F e.val))) (lift_fst _ _)
    (Prod.ext (α := B) (β := F) e.property.symm rfl) a

/-- **The boundary maps of a product projection vanish, read in `F`.** The boundary map
`π_{n+1}(B, b) → π_n(F, f)` of the projection `B × F → B`, with its fibre over `b` identified with
`F`, sends every class to the class of the constant loop. -/
theorem fibrationBoundaryOfHomeomorph_fst [Finite N] {b : B} {e : (fst B F).fiber b} {f : F}
    (he : fstFiberHomeomorph F b e = f) (a : HomotopyGroup (Option N) B b) :
    fibrationBoundaryOfHomeomorph N mem_serreFibrations_fst (fstFiberHomeomorph F b) he a =
      (⟦GenLoop.const⟧ : HomotopyGroup N F f) := by
  rw [fibrationBoundaryOfHomeomorph_apply, fibrationBoundary_fst]
  exact HomotopyGroup.homeomorphEquivOfEq_mk_const _ he

/-! ### The split short exact sequences -/

/-- **The fibre injects.** The slice `f' ↦ (b, f')` induces an injection
`π_n(F, f) → π_n(B × F, (b, f))` in every degree, split by the second projection. -/
theorem injective_homotopyGroupMap_lift_const_id (b : B) (f : F) :
    Function.Injective (HomotopyGroup.map (N := N) (x := f)
      (lift (TopCat.const b) (𝟙 F) : F ⟶ B ⊗ F).hom rfl) :=
  Function.LeftInverse.injective (g := HomotopyGroup.map (N := N) (snd B F).hom
    (x := (lift (TopCat.const b) (𝟙 F) : F ⟶ B ⊗ F) f) (y := f) rfl)
    fun a ↦ HomotopyGroup.map_map_of_comp_eq_id _ _ rfl rfl rfl a

/-- **The projection is surjective on homotopy groups.** The projection `B × F → B` induces a
surjection `π_n(B × F, (b, f)) → π_n(B, b)` in every degree, split by the slice `b' ↦ (b', f)`. -/
theorem surjective_homotopyGroupMap_fst (b : B) (f : F) :
    Function.Surjective (HomotopyGroup.map (N := N)
      (x := (lift (TopCat.const b) (𝟙 F) : F ⟶ B ⊗ F) f) (fst B F).hom rfl) := fun a ↦
  ⟨HomotopyGroup.map (lift (𝟙 B) (TopCat.const f) : B ⟶ B ⊗ F).hom rfl a,
    HomotopyGroup.map_map_of_comp_eq_id _ _ rfl rfl rfl a⟩

/-- **Exactness at `π_n(B × F)`.** A class of `π_n(B × F, (b, f))` comes from the fibre `F`, through
the slice `f' ↦ (b, f')`, exactly when its projection to `π_n(B, b)` is trivial. -/
theorem mem_range_homotopyGroupMap_lift_const_id_iff [Finite N] (b : B) (f : F)
    {d : HomotopyGroup N ↑(B ⊗ F) ((lift (TopCat.const b) (𝟙 F) : F ⟶ B ⊗ F) f)} :
    d ∈ range (HomotopyGroup.map (N := N) (lift (TopCat.const b) (𝟙 F) : F ⟶ B ⊗ F).hom rfl) ↔
      HomotopyGroup.map (fst B F).hom rfl d = (⟦GenLoop.const⟧ : HomotopyGroup N B b) :=
  mem_range_homotopyGroupMap_of_homeomorph_iff (e := (fstFiberHomeomorph F b).symm f)
    mem_serreFibrations_fst (Homeomorph.apply_symm_apply _ f) (fun _ ↦ rfl) rfl

/-! ### Lifts prescribed on the bottom face only -/

/-- **A lift prescribed only on the bottom face need not be based on its top face.** If a point
`f'` of `F` other than `f` is joined to `f`, then every generalized loop `γ` of `B` at `b` in
positive dimension has a lift along the projection `B × F → B` which is at `(b, f)` on the bottom
face `{0} × I^N`, but whose top face sends a point of the boundary of `I^N` off `(b, f)`: move the
point of `F` along a path from `f` to `f'`. -/
theorem exists_lift_fst_apply_one_ne [Nonempty N] {b : B} {f f' : F} (h : Joined f f')
    (hf' : f' ≠ f) (γ : Ω^ (Option N) B b) :
    ∃ G : C(I × I^N, ↑(B ⊗ F)),
      (∀ y, fst B F (G y) = γ ((piOptionEquivProdHomeomorph fun _ ↦ I).symm y)) ∧
        (∀ t, G (0, t) = (lift (TopCat.const b) (𝟙 F) : F ⟶ B ⊗ F) f) ∧
          ∃ t ∈ Cube.boundary N, G (1, t) ≠ (lift (TopCat.const b) (𝟙 F) : F ⟶ B ⊗ F) f := by
  let φ := piOptionEquivProdHomeomorph fun _ : Option N => I
  let G : C(I × I^N, ↑(B ⊗ F)) := ((γ : C(I^(Option N), B)).comp
    (φ.symm : C(I × I^N, I^(Option N)))).prodMk (h.somePath.toContinuousMap.comp ContinuousMap.fst)
  refine ⟨G, fun _ ↦ rfl, fun t ↦ Prod.ext (α := B) (β := F)
    (GenLoop.apply_symm_of_mem_prodBoundary γ (Cube.mk_zero_mem_prodBoundary t))
    h.somePath.source, fun _ ↦ 0, ⟨Classical.arbitrary N, .inl rfl⟩, fun hG ↦ hf' ?_⟩
  exact (h.somePath.target.symm.trans (congrArg (snd B F) hG))

end TauCeti.TopCat
