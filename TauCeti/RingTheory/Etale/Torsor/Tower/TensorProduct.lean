/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Etale.Torsor.GaloisMap
public import TauCeti.RingTheory.Etale.Torsor.Tower.Action
public import TauCeti.Topology.LocallyConstant.Algebra

import Mathlib.Data.Fintype.Order
import TauCeti.Topology.Algebra.GroupAction.Discrete

/-!
# The self-product of the colimit of a finite étale torsor tower

Let `T` be a finite étale torsor tower over a commutative ring `A`
(`TauCeti.FiniteEtaleTorsorTower`), with levels `A_i`, finite groups `G i`, colimit
`A_∞ = colim_i A_i` and profinite group `G = lim_i G i`. This file identifies the self-product
`A_∞ ⊗[A] A_∞` with the ring of locally constant functions `G → A_∞`:
`TauCeti.FiniteEtaleTorsorTower.colimTensorEquiv` is an `A_∞`-algebra isomorphism sending
`a ⊗ b` to `g ↦ a * g • b`. Geometrically, `Spec A_∞ ×_{Spec A} Spec A_∞` is the profinite
family of copies of `Spec A_∞` indexed by `G`, the limit of the finite-level statements that
`Spec A_i ×_{Spec A} Spec A_i` is the disjoint union of `|G i|` copies of `Spec A_i`. This is the
input for the completed self-product of the uniform completion of the tower.

The map is the colimit of the Galois isomorphisms `A_i ⊗[A] A_i ≃ (G i → A_i)` of the levels
(`TauCeti.Algebra.IsFiniteEtaleTorsor.galoisMap`), read along `A_i → A_∞` and `G → G i`
(`TauCeti.FiniteEtaleTorsorTower.colimTensorEquiv_map_toColimAlgHom`). It is injective because
every element of `A_∞ ⊗[A] A_∞` comes from some `A_i ⊗[A] A_i`, and the maps `G → G i` are
surjective and `A_i → A_∞` injective. It is surjective because a locally constant function on
`G` factors through some `G i` (`TauCeti.FiniteEtaleTorsorTower.exists_eq_comp_toLevelGroup`) and
takes finitely many values, all coming from a common level
(`TauCeti.FiniteEtaleTorsorTower.exists_apply_eq_toColim_toLevelGroup`).

## Main definitions

* `TauCeti.FiniteEtaleTorsorTower.colimTensorEquiv`: the isomorphism
  `A_∞ ⊗[A] A_∞ ≃ₐ[A_∞] LocallyConstant G A_∞`, `a ⊗ b ↦ (g ↦ a * g • b)`.

## Main results

* `TauCeti.FiniteEtaleTorsorTower.colimTensorEquiv_tmul`: its value on pure tensors.
* `TauCeti.FiniteEtaleTorsorTower.colimTensorEquiv_apply`: it is the Galois map
  `TauCeti.MulSemiringAction.tensorToPi` of the action of `G` on `A_∞`.
* `TauCeti.FiniteEtaleTorsorTower.colimTensorEquiv_apply_one`: evaluation at `1` is
  multiplication `A_∞ ⊗[A] A_∞ → A_∞`.
* `TauCeti.FiniteEtaleTorsorTower.colimTensorEquiv_map_toColimAlgHom`: compatibility with the
  Galois isomorphisms of the levels.
* `TauCeti.FiniteEtaleTorsorTower.exists_apply_eq_toColim_toLevelGroup`: every locally constant
  function `G → A_∞` comes from a function `G i → A_i` at some level.

## References

* P. Scholze, *Étale cohomology of diamonds*, §15, proof of Lemma 15.3.
* P. Scholze and J. Weinstein, *Berkeley lectures on p-adic geometry*, Lecture 10, proof of
  Lemma 10.1.6.
-/

public section

universe u

open TensorProduct

namespace TauCeti.FiniteEtaleTorsorTower

variable {A : Type u} [CommRing A] (T : FiniteEtaleTorsorTower A) {i : T.ι}

/-- **Locally constant functions on the limit group with values in the colimit come from a
level.** Every locally constant function `f : G → A_∞` is of the form
`g ↦ toColim i (φ (toLevelGroup i g))` for some level `i` and some `φ : G i → A_i`. -/
theorem exists_apply_eq_toColim_toLevelGroup (f : LocallyConstant T.group T.colim) :
    ∃ i, ∃ φ : T.G i → T.level i, ∀ g, f g = T.toColim i (φ (T.toLevelGroup i g)) := by
  obtain ⟨i, F, hF⟩ := T.exists_eq_comp_toLevelGroup f.isLocallyConstant
  -- The finitely many values of `F` all come from a common level `k ≥ i`.
  choose j a ha using fun h ↦ T.exists_toColim (F h)
  obtain ⟨M, hM⟩ := Finite.exists_le j
  obtain ⟨k, hik, hMk⟩ := exists_ge_ge i M
  refine ⟨k, fun h ↦ T.transition ((hM _).trans hMk) (a (T.π hik h)), fun g ↦ ?_⟩
  rw [toColim_transition, ha, π_toLevelGroup]
  exact congrFun hF g

/-- The orbit map `A_∞ → LocallyConstant G A_∞`, `b ↦ (g ↦ g • b)`, of the colimit of a tower. -/
private noncomputable def orbitAlgHom : T.colim →ₐ[A] LocallyConstant T.group T.colim where
  toFun b := ⟨fun g ↦ g • b, isLocallyConstant_smul_of_isOpen_stabilizer (T.isOpen_stabilizer b)⟩
  map_one' := LocallyConstant.ext fun g ↦ smul_one g
  map_mul' b c := LocallyConstant.ext fun g ↦ smul_mul' g b c
  map_zero' := LocallyConstant.ext fun g ↦ smul_zero g
  map_add' b c := LocallyConstant.ext fun g ↦ smul_add g b c
  commutes' a := LocallyConstant.ext fun g ↦ smul_algebraMap g a

/-- The `A_∞`-algebra map `A_∞ ⊗[A] A_∞ → LocallyConstant G A_∞`, `a ⊗ b ↦ (g ↦ a * g • b)`. -/
private noncomputable def tensorAlgHom :
    T.colim ⊗[A] T.colim →ₐ[T.colim] LocallyConstant T.group T.colim :=
  Algebra.TensorProduct.lift (LocallyConstant.constₐ T.colim) (orbitAlgHom T)
    fun _ _ ↦ .all _ _

private theorem tensorAlgHom_tmul (a b : T.colim) (g : T.group) :
    tensorAlgHom T (a ⊗ₜ b) g = a * g • b :=
  (rfl)

/-- On the image of `A_i ⊗[A] A_i`, `tensorAlgHom` is the Galois isomorphism of the level. -/
private theorem tensorAlgHom_map_toColimAlgHom (y : T.level i ⊗[A] T.level i) (g : T.group) :
    tensorAlgHom T (Algebra.TensorProduct.map (T.toColimAlgHom i) (T.toColimAlgHom i) y) g =
      T.toColim i
        (Algebra.IsFiniteEtaleTorsor.galoisMap (T.G i) A (T.level i) y (T.toLevelGroup i g)) := by
  induction y using TensorProduct.inductionOn with
  | tmul a b => simp [tensorAlgHom_tmul]
  | add y y' hy hy' => simp [hy, hy']

/-- Every element of `A_∞ ⊗[A] A_∞` comes from `A_i ⊗[A] A_i` for some level `i`. -/
private theorem exists_map_toColimAlgHom_eq (x : T.colim ⊗[A] T.colim) :
    ∃ i y, Algebra.TensorProduct.map (T.toColimAlgHom i) (T.toColimAlgHom i) y = x := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    obtain ⟨i, a, rfl⟩ := T.exists_toColim a
    obtain ⟨j, b, rfl⟩ := T.exists_toColim b
    obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
    exact ⟨k, T.transition hik a ⊗ₜ T.transition hjk b, by simp⟩
  | add x x' hx hx' =>
    obtain ⟨i, y, rfl⟩ := hx
    obtain ⟨j, y', rfl⟩ := hx'
    obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
    refine ⟨k, Algebra.TensorProduct.map (T.transition hik) (T.transition hik) y +
      Algebra.TensorProduct.map (T.transition hjk) (T.transition hjk) y', ?_⟩
    rw [map_add, ← AlgHom.comp_apply, ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp,
      ← Algebra.TensorProduct.map_comp, toColimAlgHom_comp_transition,
      toColimAlgHom_comp_transition]

private theorem tensorAlgHom_injective : Function.Injective (tensorAlgHom T) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  obtain ⟨i, y, rfl⟩ := T.exists_map_toColimAlgHom_eq x
  -- The Galois isomorphism of level `i` kills `y`, since `G → G i` is surjective and
  -- `A_i → A_∞` is injective.
  have hy : Algebra.IsFiniteEtaleTorsor.galoisMap (T.G i) A (T.level i) y = 0 := funext fun h ↦ by
    obtain ⟨g, rfl⟩ := T.toLevelGroup_surjective i h
    refine T.toColim_injective i ?_
    rw [← tensorAlgHom_map_toColimAlgHom, hx, LocallyConstant.zero_apply, Pi.zero_apply,
      map_zero]
  rw [(Algebra.IsFiniteEtaleTorsor.galoisMap (T.G i) A (T.level i)).injective
    (hy.trans (map_zero _).symm), map_zero]

private theorem tensorAlgHom_surjective : Function.Surjective (tensorAlgHom T) := fun f ↦ by
  obtain ⟨i, φ, hφ⟩ := T.exists_apply_eq_toColim_toLevelGroup f
  refine ⟨Algebra.TensorProduct.map (T.toColimAlgHom i) (T.toColimAlgHom i)
    ((Algebra.IsFiniteEtaleTorsor.galoisMap (T.G i) A (T.level i)).symm φ),
    LocallyConstant.ext fun g ↦ ?_⟩
  rw [tensorAlgHom_map_toColimAlgHom, AlgEquiv.apply_symm_apply, hφ]

/-- **The self-product of the colimit of a tower.** The colimit `A_∞` of a finite étale torsor
tower over `A`, with its limit group `G`, satisfies `A_∞ ⊗[A] A_∞ ≃ LocallyConstant G A_∞` as
`A_∞`-algebras (through the left factor), by `a ⊗ b ↦ (g ↦ a * g • b)`
(`colimTensorEquiv_tmul`). -/
noncomputable def colimTensorEquiv :
    T.colim ⊗[A] T.colim ≃ₐ[T.colim] LocallyConstant T.group T.colim :=
  AlgEquiv.ofBijective (tensorAlgHom T) ⟨tensorAlgHom_injective T, tensorAlgHom_surjective T⟩

/-- The self-product isomorphism of the colimit on a pure tensor: the left factor becomes a
constant function and the right factor its orbit map. -/
@[simp]
theorem colimTensorEquiv_tmul (a b : T.colim) (g : T.group) :
    T.colimTensorEquiv (a ⊗ₜ b) g = a * g • b :=
  (rfl)

/-- The self-product isomorphism of the colimit is the Galois map
`TauCeti.MulSemiringAction.tensorToPi` of the action of the limit group on the colimit. -/
theorem colimTensorEquiv_apply (x : T.colim ⊗[A] T.colim) (g : T.group) :
    T.colimTensorEquiv x g = MulSemiringAction.tensorToPi A T.colim T.group x g := by
  induction x using TensorProduct.inductionOn with
  | tmul a b => simp
  | add x x' hx hx' => simp [hx, hx']

/-- Evaluating the self-product isomorphism of the colimit at the identity of the limit group is
multiplication `A_∞ ⊗[A] A_∞ → A_∞`. -/
theorem colimTensorEquiv_apply_one (x : T.colim ⊗[A] T.colim) :
    T.colimTensorEquiv x 1 = Algebra.TensorProduct.lmul' A x := by
  rw [colimTensorEquiv_apply, MulSemiringAction.tensorToPi_apply_one]

/-- **Compatibility with the levels.** On the image of `A_i ⊗[A] A_i`, the self-product
isomorphism of the colimit is the Galois isomorphism `A_i ⊗[A] A_i ≃ (G i → A_i)` of the level,
read along `G → G i` and `A_i → A_∞`. -/
theorem colimTensorEquiv_map_toColimAlgHom (y : T.level i ⊗[A] T.level i) (g : T.group) :
    T.colimTensorEquiv
        (Algebra.TensorProduct.map (T.toColimAlgHom i) (T.toColimAlgHom i) y) g =
      T.toColim i
        (Algebra.IsFiniteEtaleTorsor.galoisMap (T.G i) A (T.level i) y (T.toLevelGroup i g)) :=
  tensorAlgHom_map_toColimAlgHom T y g

end TauCeti.FiniteEtaleTorsorTower
