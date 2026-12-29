/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Induction.Parabolic
public import TauCeti.RepresentationTheory.Smooth.Jacquet.Basic

/-!
# First adjointness: the Jacquet functor is left adjoint to parabolic induction

Let `P` be a topological group with a Levi decomposition `P = M ⋉ N`, given by a continuous
homomorphism `φ : P →ₜ* M` with kernel `N` and a continuous section `ι : M →ₜ* P` of `φ`. The
Jacquet functor `V ↦ V_N`, with `M` acting through `ι`, is left adjoint to inflation along `φ`:

`Hom_M(V_N, W) ≅ Hom_P(V, W)`.

If `P` is a subgroup of `G`, composing with Frobenius reciprocity for smooth induction from `P` to
`G` gives **first adjointness**, also called Frobenius reciprocity for parabolic induction:

`Hom_M(V_N, W) ≅ Hom_G(V, Ind_P^G W)`, by `f ↦ (v ↦ (g ↦ f [g v]))`,

for smooth representations `V` of `G` and `W` of `M`. Both functors are unnormalised, and the
adjunction holds over every commutative ring of coefficients.

## Main definitions

* `TauCeti.SmoothRep.jacquetResAdjunction`: the adjunction between the Jacquet functor and
  inflation.
* `TauCeti.SmoothRep.jacquetParabolicIndAdjunction`: first adjointness for the unnormalised
  functors.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), Theorem 3.2.4.
-/

public section

open CategoryTheory Representation

namespace TauCeti.SmoothRep

universe u v v' w

section Inflation

variable (A : Type u) [CommRing A] {P : Type v} [Group P] [TopologicalSpace P]
  [SeparatelyContinuousMul P] {M : Type v'} [Group M] [TopologicalSpace M] {N : Subgroup P}
  [N.Normal]

omit [SeparatelyContinuousMul P] [N.Normal] in
/-- The class in `V_N` of the translate `p v` is the translate by `ι (φ p)` of the class of `v`,
because `p` and `ι (φ p)` differ by an element of `N`. -/
private theorem coinvariantsMk_apply {φ : P →ₜ* M} {ι : M →ₜ* P} (hι : ∀ m, φ (ι m) = m)
    (hN : (φ : P →* M).ker ≤ N) {V : Type*} [AddCommGroup V] [Module A V]
    (ρ : Representation A P V) (p : P) (v : V) :
    Coinvariants.mk (ρ.comp N.subtype) (ρ p v) =
      Coinvariants.mk (ρ.comp N.subtype) (ρ (ι (φ p)) v) := by
  have hn : p * (ι (φ p))⁻¹ ∈ N := hN <| MonoidHom.mem_ker.2 <| by
    rw [map_mul, map_inv, mul_inv_eq_one]
    exact (hι (φ p)).symm
  have h := Coinvariants.mk_self_apply (ρ.comp N.subtype) ⟨_, hn⟩ (ρ (ι (φ p)) v)
  rw [← h, MonoidHom.comp_apply, N.subtype_apply, ← mul_apply_eq_comp, ← map_mul,
    inv_mul_cancel_right]

section

variable {A} {φ : P →ₜ* M} {ι : M →ₜ* P} {V : SmoothRep.{w} A P} {W : SmoothRep.{w} A M}

/-- A morphism out of the Jacquet module, composed with the projection `V → V_N`, as a morphism to
the inflation. -/
private noncomputable def toInflation (hι : ∀ m, φ (ι m) = m) (hN : (φ : P →* M).ker ≤ N)
    (f : (jacquetFunctor A N ι).obj V ⟶ W) : V ⟶ (resFunctor A φ).obj W :=
  ObjectProperty.homMk <| Rep.ofHom
    ⟨f.hom.hom.toLinearMap ∘ₗ Coinvariants.mk (V.obj.ρ.comp N.subtype), fun p ↦
      LinearMap.ext fun v ↦
        (congrArg f.hom.hom (coinvariantsMk_apply A hι hN V.obj.ρ p v)).trans
          (Rep.hom_comm_apply f.hom (φ p) (Coinvariants.mk (V.obj.ρ.comp N.subtype) v))⟩

private theorem toInflation_apply (hι : ∀ m, φ (ι m) = m) (hN : (φ : P →* M).ker ≤ N)
    (f : (jacquetFunctor A N ι).obj V ⟶ W) (v : V.obj) :
    (toInflation hι hN f).hom.hom v = f.hom.hom (Coinvariants.mk (V.obj.ρ.comp N.subtype) v) :=
  rfl

/-- The morphism out of the Jacquet module induced by a morphism to an inflation. -/
private noncomputable def ofInflation (hι : ∀ m, φ (ι m) = m) (hN : N ≤ (φ : P →* M).ker)
    (g : V ⟶ (resFunctor A φ).obj W) : (jacquetFunctor A N ι).obj V ⟶ W :=
  ObjectProperty.homMk <| Rep.ofHom
    ⟨Coinvariants.lift (V.obj.ρ.comp N.subtype) g.hom.hom.toLinearMap fun n ↦
        LinearMap.ext fun v ↦ by
          -- `N` acts trivially on the inflation of `W`, because `φ` is trivial on `N`.
          have hn : φ n = 1 := MonoidHom.mem_ker.1 (hN n.property)
          exact (Rep.hom_comm_apply g.hom (n : P) v).trans
            ((congrArg (W.obj.ρ · (g.hom.hom v)) hn).trans
              (LinearMap.congr_fun (map_one W.obj.ρ) _)),
      fun m ↦ LinearMap.ext fun x ↦ by
        induction x using Coinvariants.induction_on with | h v => ?_
        exact (Rep.hom_comm_apply g.hom (ι m) v).trans
          (congrArg (W.obj.ρ · (g.hom.hom v)) (hι m))⟩

private theorem ofInflation_apply_mk (hι : ∀ m, φ (ι m) = m) (hN : N ≤ (φ : P →* M).ker)
    (g : V ⟶ (resFunctor A φ).obj W) (v : V.obj) :
    (ofInflation hι hN g).hom.hom (Coinvariants.mk (V.obj.ρ.comp N.subtype) v) = g.hom.hom v :=
  rfl

end

/-- Two morphisms of smooth representations are equal if they agree on vectors. -/
private theorem hom_ext_apply {H : Type*} [Group H] [TopologicalSpace H] {V W : SmoothRep.{w} A H}
    {f g : V ⟶ W} (h : ∀ v, f.hom.hom v = g.hom.hom v) : f = g :=
  ObjectProperty.hom_ext _ <| Rep.hom_ext <| IntertwiningMap.ext <| LinearMap.ext h

/-- Two morphisms out of a Jacquet module are equal if they agree on classes. -/
private theorem jacquet_hom_ext_apply {ι : M →ₜ* P} {V : SmoothRep.{w} A P} {W : SmoothRep.{w} A M}
    {f g : (jacquetFunctor A N ι).obj V ⟶ W}
    (h : ∀ v, f.hom.hom (Coinvariants.mk (V.obj.ρ.comp N.subtype) v) =
      g.hom.hom (Coinvariants.mk (V.obj.ρ.comp N.subtype) v)) : f = g :=
  hom_ext_apply A fun x ↦ by
    induction x using Coinvariants.induction_on with | h v => ?_
    exact h v

/-- **The Jacquet functor is left adjoint to inflation.** Let `φ : P →ₜ* M` have kernel `N` and a
continuous section `ι : M →ₜ* P`. Morphisms `V_N ⟶ W` of smooth representations of `M`
correspond to morphisms from `V` to the inflation of `W` along `φ`, by composition with the
projection `V → V_N`. -/
noncomputable def jacquetResAdjunction (φ : P →ₜ* M) (ι : M →ₜ* P) (hι : ∀ m, φ (ι m) = m)
    (hN : N = (φ : P →* M).ker) :
    jacquetFunctor.{w} A N ι ⊣ resFunctor A φ :=
  Adjunction.mkOfHomEquiv
    { homEquiv _ _ :=
        { toFun := toInflation hι hN.ge
          invFun := ofInflation hι hN.le
          left_inv f := jacquet_hom_ext_apply A fun v ↦
            (ofInflation_apply_mk hι hN.le _ v).trans (toInflation_apply hι hN.ge f v)
          right_inv g := hom_ext_apply A fun v ↦
            (toInflation_apply hι hN.ge _ v).trans (ofInflation_apply_mk hι hN.le g v) }
      homEquiv_naturality_left_symm f g := jacquet_hom_ext_apply A fun v ↦
        (ofInflation_apply_mk hι hN.le (f ≫ g) v).trans <| .symm <|
          (congrArg (ofInflation hι hN.le g).hom.hom
            (jacquetFunctor_map_hom_hom_apply_mk N ι f v)).trans
              (ofInflation_apply_mk hι hN.le g (f.hom.hom v))
      homEquiv_naturality_right f g := hom_ext_apply A fun v ↦
        (toInflation_apply hι hN.ge (f ≫ g) v).trans <|
          congrArg g.hom.hom (toInflation_apply hι hN.ge f v).symm }

variable {A} (φ : P →ₜ* M) (ι : M →ₜ* P) (hι : ∀ m, φ (ι m) = m) (hN : N = (φ : P →* M).ker)

/-- The adjunction between the Jacquet functor and inflation sends `f : V_N ⟶ W` to
`v ↦ f [v]`. -/
theorem jacquetResAdjunction_homEquiv_apply_hom_hom_apply {V : SmoothRep.{w} A P}
    {W : SmoothRep.{w} A M} (f : (jacquetFunctor A N ι).obj V ⟶ W) (v : V.obj) :
    ((jacquetResAdjunction A φ ι hι hN).homEquiv V W f).hom.hom v =
      f.hom.hom (Coinvariants.mk (V.obj.ρ.comp N.subtype) v) := by
  rw [jacquetResAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  exact toInflation_apply hι hN.ge f v

/-- The adjunction between the Jacquet functor and inflation sends a morphism `g` from `V` to the
inflation of `W` to `[v] ↦ g v`. -/
theorem jacquetResAdjunction_homEquiv_symm_apply_hom_hom_apply_mk {V : SmoothRep.{w} A P}
    {W : SmoothRep.{w} A M} (g : V ⟶ (resFunctor A φ).obj W) (v : V.obj) :
    (((jacquetResAdjunction A φ ι hι hN).homEquiv V W).symm g).hom.hom
        (Coinvariants.mk (V.obj.ρ.comp N.subtype) v) = g.hom.hom v := by
  rw [jacquetResAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  exact ofInflation_apply_mk hι hN.le g v

end Inflation

section ParabolicInduction

variable (A : Type u) [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] {P : Subgroup G} {M : Type v'} [Group M] [TopologicalSpace M]
  {N : Subgroup P} [N.Normal]

/-- **First adjointness**, for the unnormalised functors: the Jacquet functor `V ↦ V_N` on smooth
representations of `G` is left adjoint to parabolic induction from `M`. Here `φ : P →ₜ* M` has
kernel `N` and a continuous section `ι : M →ₜ* P`. -/
noncomputable def jacquetParabolicIndAdjunction (φ : P →ₜ* M) (ι : M →ₜ* P)
    (hι : ∀ m, φ (ι m) = m) (hN : N = (φ : P →* M).ker) :
    resFunctor.{max v w} A (⟨P.subtype, continuous_subtypeVal⟩ : P →ₜ* G) ⋙ jacquetFunctor A N ι ⊣
      parabolicInd.{u, v, v', w} A P φ :=
  (resIndAdjunction A P).comp (jacquetResAdjunction A φ ι hι hN)

variable {A} (φ : P →ₜ* M) (ι : M →ₜ* P) (hι : ∀ m, φ (ι m) = m) (hN : N = (φ : P →* M).ker)

/-- First adjointness sends `f : V_N ⟶ W` to `v ↦ (g ↦ f [g v])`. -/
theorem jacquetParabolicIndAdjunction_homEquiv_apply_hom_hom_apply_val_val
    {V : SmoothRep.{max v w} A G} {W : SmoothRep.{max v w} A M}
    (f : (jacquetFunctor A N ι).obj ((resFunctor A
      (⟨P.subtype, continuous_subtypeVal⟩ : P →ₜ* G)).obj V) ⟶ W) (v : V.obj) (g : G) :
    (((jacquetParabolicIndAdjunction.{u, v, v', w} A φ ι hι hN).homEquiv V W f).hom.hom
      v).val.val g =
        f.hom.hom (Coinvariants.mk (((resFunctor A
          (⟨P.subtype, continuous_subtypeVal⟩ : P →ₜ* G)).obj V).obj.ρ.comp N.subtype)
            (V.obj.ρ g v)) := by
  have h₁ : (jacquetParabolicIndAdjunction.{u, v, v', w} A φ ι hι hN).homEquiv V W f =
      resIndHomEquiv V _ ((jacquetResAdjunction A φ ι hι hN).homEquiv _ W f).hom := by
    rw [← resIndAdjunction_homEquiv_apply, jacquetParabolicIndAdjunction, Adjunction.comp_homEquiv]
    rfl
  rw [h₁]
  exact (resIndHomEquiv_apply_hom_hom_apply_val_val _ v g).trans
    (jacquetResAdjunction_homEquiv_apply_hom_hom_apply φ ι hι hN f (V.obj.ρ g v))

/-- The inverse of first adjointness sends `F : V ⟶ Ind_P^G W` to `[v] ↦ F(v)(1)`. -/
theorem jacquetParabolicIndAdjunction_homEquiv_symm_apply_hom_hom_apply_mk
    {V : SmoothRep.{max v w} A G} {W : SmoothRep.{max v w} A M}
    (F : V ⟶ (parabolicInd.{u, v, v', w} A P φ).obj W) (v : V.obj) :
    (((jacquetParabolicIndAdjunction.{u, v, v', w} A φ ι hι hN).homEquiv V W).symm F).hom.hom
        (Coinvariants.mk (((resFunctor A
          (⟨P.subtype, continuous_subtypeVal⟩ : P →ₜ* G)).obj V).obj.ρ.comp N.subtype) v) =
      (F.hom.hom v).val.val 1 := by
  obtain ⟨f, rfl⟩ :=
    ((jacquetParabolicIndAdjunction.{u, v, v', w} A φ ι hι hN).homEquiv V W).surjective F
  rw [Equiv.symm_apply_apply,
    jacquetParabolicIndAdjunction_homEquiv_apply_hom_hom_apply_val_val, map_one]
  rfl

end ParabolicInduction

end TauCeti.SmoothRep
