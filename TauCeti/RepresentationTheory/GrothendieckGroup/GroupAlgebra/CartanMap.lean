/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.CartanMap.ExtendScalars
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.BaseChange
public import TauCeti.RepresentationTheory.OfModule

/-!
# The Cartan map of a group algebra commutes with extension of scalars

Let `k → K` be a homomorphism of commutative rings and `G` a finite monoid. Extension of
scalars along the induced ring homomorphism `k[G] →+* K[G]` sends finitely generated
projective `k[G]`-modules to finitely generated projective `K[G]`-modules
(`RingHom.finiteProjectiveModulesK0Extend`), and, for fields `k → K`,
`TauCeti.groupAlgebraBaseChangeK0` is extension of scalars on the Grothendieck groups of
finite modules. The Cartan maps of `k[G]` and `K[G]` intertwine the two extensions:

```text
K₀(proj k[G]) --extend--> K₀(proj K[G])
    |                          |
 cartan                     cartan
    v                          v
G₀(k[G])      --extend--> G₀(K[G])
```

The point is the module identification `TauCeti.balancedExtensionMonoidAlgebraEquiv`:
extending a `k[G]`-module `M` along `k[G] → K[G]` gives the scalar extension `K ⊗[k] M` of
the corresponding representation, with `G` acting on the second factor.

## Main results

* `TauCeti.balancedExtensionMonoidAlgebraEquiv`: extension of scalars of a `k[G]`-module
  along `k[G] →+* K[G]` is the scalar extension of its representation.
* `TauCeti.cartanMap_groupAlgebraBaseChangeK0`: the commutation, pointwise.
* `TauCeti.groupAlgebraBaseChangeK0_comp_cartanMap`: the commutation as an equality of
  homomorphisms.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, Springer GTM 42 (1977), Part III,
  §14.1, for extension of scalars of representations and its effect on Grothendieck groups.
-/

public section

open CategoryTheory TensorProduct
open scoped MonoidAlgebra

namespace TauCeti

universe u

variable {G : Type u} [Monoid G] [Finite G]

section ModuleIso

variable {k : Type u} (K : Type u) [CommRing k] [CommRing K] [Algebra k K]
variable {M : Type u} [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]

omit [Finite G] in
/-- The action of a basis element of `K[G]` on a scalar-extended representation, computed
through its algebra homomorphism: `single g b` sends `c ⊗ m` to `(b * c) ⊗ (g • m)`. -/
private theorem asAlgebraHom_single_tmul_baseChange (g : G) (b c : K) (m : M) :
    ((Representation.ofModule' (k := k) (G := G) M).baseChange K).asAlgebraHom
        (MonoidAlgebra.single g b) (c ⊗ₜ[k] m) =
      (b * c) ⊗ₜ[k] ((MonoidAlgebra.single g (1 : k) : k[G]) • m) := by
  rw [Representation.asAlgebraHom_single, Representation.baseChange_apply,
    LinearMap.smul_apply, LinearMap.baseChange_tmul, Representation.ofModule'_apply,
    TensorProduct.smul_tmul', smul_eq_mul]

omit [Finite G] in
/-- The scalar action on the module underlying a scalar-extended representation is given by
its algebra homomorphism. -/
private theorem smul_baseChange_asModule (a : K[G])
    (x : ((Representation.ofModule' (k := k) (G := G) M).baseChange K).asModule) :
    a • x = ((Representation.ofModule' (k := k) (G := G) M).baseChange K).asAlgebraHom a x :=
  rfl

/-- The semilinear map `m ↦ 1 ⊗ m` from a `k[G]`-module to the scalar extension of the
corresponding representation, along the coefficient extension `k[G] →+* K[G]`. -/
private noncomputable def baseChangeOneTmul :
    M →ₛₗ[(MonoidAlgebra.mapRingHom G (algebraMap k K))]
      ((Representation.ofModule' (k := k) (G := G) M).baseChange K).asModule where
  toFun m := 1 ⊗ₜ[k] m
  map_add' _ _ := TensorProduct.tmul_add _ _ _
  map_smul' r m := by
    induction r using MonoidAlgebra.induction_linear with
    | zero =>
        change (1 : K) ⊗ₜ[k] ((0 : k[G]) • m) =
          ((Representation.ofModule' (k := k) (G := G) M).baseChange K).asAlgebraHom
            ((MonoidAlgebra.mapRingHom G (algebraMap k K)) 0) (1 ⊗ₜ[k] m)
        simp
    | add a b ha hb =>
        have ha' : (1 : K) ⊗ₜ[k] (a • m) =
            ((Representation.ofModule' (k := k) (G := G) M).baseChange K).asAlgebraHom
              ((MonoidAlgebra.mapRingHom G (algebraMap k K)) a) (1 ⊗ₜ[k] m) := ha
        have hb' : (1 : K) ⊗ₜ[k] (b • m) =
            ((Representation.ofModule' (k := k) (G := G) M).baseChange K).asAlgebraHom
              ((MonoidAlgebra.mapRingHom G (algebraMap k K)) b) (1 ⊗ₜ[k] m) := hb
        change (1 : K) ⊗ₜ[k] ((a + b) • m) =
          ((Representation.ofModule' (k := k) (G := G) M).baseChange K).asAlgebraHom
            ((MonoidAlgebra.mapRingHom G (algebraMap k K)) (a + b)) (1 ⊗ₜ[k] m)
        rw [add_smul, TensorProduct.tmul_add, ha', hb', map_add, map_add, LinearMap.add_apply]
    | single g c =>
        have hmap : (MonoidAlgebra.mapRingHom G (algebraMap k K))
            (MonoidAlgebra.single g c : k[G]) =
          (MonoidAlgebra.single g (algebraMap k K c) : K[G]) := by
          simp [MonoidAlgebra.mapRingHom]
        have hact : (MonoidAlgebra.single g c : k[G]) • m =
            c • ((MonoidAlgebra.single g (1 : k) : k[G]) • m) := by
          rw [show (MonoidAlgebra.single g c : k[G]) =
            (MonoidAlgebra.single (1 : G) c : k[G]) * (MonoidAlgebra.single g (1 : k) : k[G]) by
              rw [MonoidAlgebra.single_mul_single, one_mul, mul_one]]
          have hsc : algebraMap k k[G] c = (MonoidAlgebra.single (1 : G) c : k[G]) := by
            simp [MonoidAlgebra.coe_algebraMap]
          rw [mul_smul, ← hsc]
          exact IsScalarTower.algebraMap_smul k[G] _ _
        change (1 : K) ⊗ₜ[k] ((MonoidAlgebra.single g c : k[G]) • m) =
          ((Representation.ofModule' (k := k) (G := G) M).baseChange K).asAlgebraHom
            ((MonoidAlgebra.mapRingHom G (algebraMap k K)) (MonoidAlgebra.single g c)) (1 ⊗ₜ[k] m)
        rw [hmap, asAlgebraHom_single_tmul_baseChange, hact, TensorProduct.tmul_smul,
          TensorProduct.smul_tmul', Algebra.smul_def, mul_one]

/-- The `K[G]`-linear map from the scalar extension of a representation back to the
extension of scalars of the module, `c ⊗ m ↦ (single 1 c) ⊗ m`. -/
private noncomputable def baseChangeTmulInv :
    ((Representation.ofModule' (k := k) (G := G) M).baseChange K).asModule →ₗ[K[G]]
      BalancedExtension (MonoidAlgebra.mapRingHom G (algebraMap k K)) M :=
  letI : Module k (BalancedExtension (MonoidAlgebra.mapRingHom G (algebraMap k K)) M) :=
    BalancedExtension.moduleBase (MonoidAlgebra.mapRingHom G (algebraMap k K)) M k
  { toFun := (TensorProduct.lift
      { toFun := fun c =>
          { toFun := fun m =>
              BalancedExtension.tmul (MonoidAlgebra.mapRingHom G (algebraMap k K))
                (MonoidAlgebra.single (1 : G) c) m
            map_add' := fun _ _ => BalancedExtension.tmul_add _ _ _
            map_smul' := fun r m => by
              have hrr : (algebraMap k k[G] r) = (MonoidAlgebra.single (1 : G) r : k[G]) := rfl
              have hmap1 : (MonoidAlgebra.mapRingHom G (algebraMap k K))
                    (MonoidAlgebra.single (1 : G) r : k[G]) =
                  (MonoidAlgebra.single (1 : G) (algebraMap k K r) : K[G]) := by
                simp [MonoidAlgebra.mapRingHom]
              have e1 : BalancedExtension.tmul (MonoidAlgebra.mapRingHom G (algebraMap k K))
                    (MonoidAlgebra.single (1 : G) c)
                    ((algebraMap k k[G] r) • m) =
                  BalancedExtension.tmul (MonoidAlgebra.mapRingHom G (algebraMap k K))
                    (MonoidAlgebra.single (1 : G) (c * algebraMap k K r)) m := by
                rw [hrr, BalancedExtension.tmul_smul, hmap1,
                  MonoidAlgebra.single_mul_single, mul_one]
              have hrr2 : (algebraMap k K[G] r) =
                  (MonoidAlgebra.single (1 : G) (algebraMap k K r) : K[G]) := rfl
              change BalancedExtension.tmul (MonoidAlgebra.mapRingHom G (algebraMap k K))
                  (MonoidAlgebra.single (1 : G) c) (r • m) =
                (algebraMap k K[G] r) •
                  BalancedExtension.tmul (MonoidAlgebra.mapRingHom G (algebraMap k K))
                    (MonoidAlgebra.single (1 : G) c) m
              rw [← IsScalarTower.algebraMap_smul k[G] r m, e1, BalancedExtension.smul_tmul,
                hrr2, MonoidAlgebra.single_mul_single, mul_one,
                mul_comm c (algebraMap k K r)] }
        map_add' := fun _ _ => by
          apply LinearMap.ext
          intro m
          simp [← BalancedExtension.add_tmul]
        map_smul' := fun r c => by
          apply LinearMap.ext
          intro m
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply]
          have hrr2 : (algebraMap k K[G] r) =
              (MonoidAlgebra.single (1 : G) (algebraMap k K r) : K[G]) := rfl
          have e2 : r •
                BalancedExtension.tmul (MonoidAlgebra.mapRingHom G (algebraMap k K))
                  (MonoidAlgebra.single (1 : G) c) m =
              BalancedExtension.tmul (MonoidAlgebra.mapRingHom G (algebraMap k K))
                (MonoidAlgebra.single (1 : G) (algebraMap k K r * c)) m := by
            change (algebraMap k K[G] r) •
                BalancedExtension.tmul (MonoidAlgebra.mapRingHom G (algebraMap k K))
                  (MonoidAlgebra.single (1 : G) c) m = _
            rw [BalancedExtension.smul_tmul, hrr2,
              MonoidAlgebra.single_mul_single, mul_one]
          change BalancedExtension.tmul (MonoidAlgebra.mapRingHom G (algebraMap k K))
              (MonoidAlgebra.single (1 : G) (r • c)) m =
            r •
              BalancedExtension.tmul (MonoidAlgebra.mapRingHom G (algebraMap k K))
                (MonoidAlgebra.single (1 : G) c) m
          rw [Algebra.smul_def, e2] } :
      K ⊗[k] M →ₗ[k] BalancedExtension (MonoidAlgebra.mapRingHom G (algebraMap k K)) M)
    map_add' := map_add _
    map_smul' := fun a x => by
      induction x using TensorProduct.inductionOn with
      | add x y hx hy =>
          rw [map_add, smul_add, ← hx, ← hy]
          exact (congrArg _
            (smul_add
              (A := ((Representation.ofModule' (k := k) (G := G) M).baseChange K).asModule)
              a x y)).trans (map_add _ _ _)
      | tmul c m =>
          set t : ((Representation.ofModule' (k := k) (G := G) M).baseChange K).asModule :=
            c ⊗ₜ[k] m with ht
          rw [smul_baseChange_asModule]
          induction a using MonoidAlgebra.induction_linear with
          | zero =>
              have h0 : ((Representation.ofModule' (k := k) (G := G) M).baseChange K).asAlgebraHom
                  (0 : K[G]) t = 0 := by
                rw [map_zero]
                exact LinearMap.zero_apply t
              rw [h0, map_zero]
              exact (zero_smul K[G] _).symm
          | add a b ha hb =>
              rw [map_add, LinearMap.add_apply]
              refine (map_add _ _ _).trans ?_
              rw [ha, hb, ← add_smul]
              congr 1
          | single g b =>
              rw [ht, asAlgebraHom_single_tmul_baseChange]
              simp only [TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk]
              rw [BalancedExtension.tmul_smul,
                show (RingHom.id K[G]) (MonoidAlgebra.single g b) =
                  MonoidAlgebra.single g b from RingHom.id_apply _,
                BalancedExtension.smul_tmul]
              congr 1
              rw [show (MonoidAlgebra.mapRingHom G (algebraMap k K))
                  (MonoidAlgebra.single g (1 : k) : k[G]) =
                (MonoidAlgebra.single g (1 : K) : K[G]) by simp [MonoidAlgebra.mapRingHom]]
              simp only [MonoidAlgebra.single_mul_single, mul_one, one_mul] }

omit [Finite G] in
/-- The inverse map of the balanced-extension identification, on pure tensors. -/
private theorem baseChangeTmulInv_tmul (c : K) (m : M) :
    baseChangeTmulInv K (c ⊗ₜ[k] m) =
      BalancedExtension.tmul (MonoidAlgebra.mapRingHom G (algebraMap k K))
        (MonoidAlgebra.single (1 : G) c) m :=
  rfl

/-- The forward map of the balanced-extension identification: extension of scalars of a
`k[G]`-module, viewed through the balanced tensor product, maps to the scalar extension
of the corresponding representation. -/
private noncomputable def baseChangeFwd :
    BalancedExtension (MonoidAlgebra.mapRingHom G (algebraMap k K)) M →ₗ[K[G]]
      ((Representation.ofModule' (k := k) (G := G) M).baseChange K).asModule where
  toFun := BalancedExtension.lift (baseChangeOneTmul K)
  map_add' := by
    intro x y
    exact _root_.map_add _ _ _
  map_smul' := by
    intro s x
    exact _root_.map_smul _ _ _

omit [Finite G] in
/-- The forward map of the balanced-extension identification, on pure tensors. -/
private theorem baseChangeFwd_tmul (s : K[G]) (p : M) :
    baseChangeFwd K
        (BalancedExtension.tmul (MonoidAlgebra.mapRingHom G (algebraMap k K)) s p) =
      s • (baseChangeOneTmul K) p := by
  exact BalancedExtension.lift_tmul _ _ _

/-- **Extension of scalars of a group-algebra module is scalar extension of the
representation.** For a `k[G]`-module `M`, extension of scalars along the coefficient
extension `k[G] →+* K[G]` is the scalar extension `K ⊗[k] M` of the representation of `G`
on `M`, as a `K[G]`-module. -/
noncomputable def balancedExtensionMonoidAlgebraEquiv :
    BalancedExtension (MonoidAlgebra.mapRingHom G (algebraMap k K)) M ≃ₗ[K[G]]
      ((Representation.ofModule' (k := k) (G := G) M).baseChange K).asModule :=
  LinearEquiv.ofLinearMap (baseChangeFwd K) (baseChangeTmulInv K)
    (by
      apply LinearMap.ext
      intro x
      induction x using TensorProduct.inductionOn with
      | add x y hx hy =>
          refine (map_add _ _ _).trans ?_
          rw [hx, hy]
          exact (map_add _ _ _).symm
      | tmul c m =>
          change baseChangeFwd K (baseChangeTmulInv K (c ⊗ₜ[k] m)) = c ⊗ₜ[k] m
          rw [baseChangeTmulInv_tmul, baseChangeFwd_tmul, smul_baseChange_asModule,
            show (baseChangeOneTmul K) m = (1 : K) ⊗ₜ[k] m from rfl]
          have h1 : ((Representation.ofModule' (k := k) (G := G) M).baseChange K).asAlgebraHom
                (MonoidAlgebra.single (1 : G) c) ((1 : K) ⊗ₜ[k] m) = c ⊗ₜ[k] m := by
            rw [asAlgebraHom_single_tmul_baseChange, mul_one, ← MonoidAlgebra.one_def,
              one_smul]
          rw [h1])
    (by
      apply BalancedExtension.hom_ext
      intro m
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply]
      rw [baseChangeFwd_tmul, one_smul,
        show (baseChangeOneTmul K) m = (1 : K) ⊗ₜ[k] m from rfl, baseChangeTmulInv_tmul,
        ← MonoidAlgebra.one_def])

omit [Finite G] in
/-- The inverse identification, on pure tensors: `c ⊗ₜ p` maps back to the balanced tensor
of `p` against the basis element `single 1 c`. -/
@[simp]
theorem balancedExtensionMonoidAlgebraEquiv_symm_tmul (c : K) (p : M) :
    (balancedExtensionMonoidAlgebraEquiv K).symm (c ⊗ₜ[k] p) =
      BalancedExtension.tmul (MonoidAlgebra.mapRingHom G (algebraMap k K))
        (MonoidAlgebra.single (1 : G) c) p := by
  simp only [balancedExtensionMonoidAlgebraEquiv, LinearEquiv.symm_ofLinearMap,
    LinearEquiv.coe_ofLinearMap]
  exact baseChangeTmulInv_tmul K c p

omit [Finite G] in
/-- The identification of extension of scalars with scalar extension of the
representation, on the pure tensor `1 ⊗ p`: the balanced tensor `1 ⊗ p` maps to
`1 ⊗ₜ p`. -/
@[simp]
theorem balancedExtensionMonoidAlgebraEquiv_tmul_one (p : M) :
    balancedExtensionMonoidAlgebraEquiv K
        (BalancedExtension.tmul (MonoidAlgebra.mapRingHom G (algebraMap k K)) (1 : K[G]) p) =
      (1 : K) ⊗ₜ[k] p := by
  rw [MonoidAlgebra.one_def, ← balancedExtensionMonoidAlgebraEquiv_symm_tmul]
  exact LinearEquiv.apply_symm_apply _ _

omit [Finite G] in
/-- The identification of extension of scalars with scalar extension of the
representation, on pure tensors: the balanced tensor `s ⊗ p` maps to the action of `s` on
the image of `1 ⊗ p`. -/
@[simp]
theorem balancedExtensionMonoidAlgebraEquiv_tmul (s : K[G]) (p : M) :
    balancedExtensionMonoidAlgebraEquiv K
        (BalancedExtension.tmul (MonoidAlgebra.mapRingHom G (algebraMap k K)) s p) =
      s • balancedExtensionMonoidAlgebraEquiv K
        (BalancedExtension.tmul (MonoidAlgebra.mapRingHom G (algebraMap k K)) (1 : K[G]) p) := by
  simp only [balancedExtensionMonoidAlgebraEquiv, LinearEquiv.coe_ofLinearMap]
  rw [baseChangeFwd_tmul, baseChangeFwd_tmul, one_smul]

end ModuleIso

section CartanCommute

variable {k : Type u} (K : Type u) [Field k] [Field K] [Algebra k K]

/-- **The Cartan map of a group algebra commutes with extension of scalars**, as an equality
of homomorphisms: extension of scalars on `G₀` after the Cartan map of `k[G]` is the Cartan
map of `K[G]` after extension of scalars on `K₀`. -/
theorem groupAlgebraBaseChangeK0_comp_cartanMap :
    (groupAlgebraBaseChangeK0 K (G := G)).toAddMonoidHom.comp (cartanMap k[G]) =
      (cartanMap K[G]).comp
        ((MonoidAlgebra.mapRingHom G (algebraMap k K)).finiteProjectiveModulesK0Extend) := by
  apply ExactK0.hom_ext
  intro P
  change groupAlgebraBaseChangeK0 K (cartanMap k[G] (ExactK0.of P)) =
    cartanMap K[G]
      ((MonoidAlgebra.mapRingHom G (algebraMap k K)).finiteProjectiveModulesK0Extend
        (ExactK0.of P))
  rw [RingHom.finiteProjectiveModulesK0Extend_of, cartanMap_of, cartanMap_of]
  let _ : Module k P.obj := Module.compHom _ (algebraMap k k[G])
  let _ : IsScalarTower k k[G] P.obj :=
    IsScalarTower.of_algebraMap_smul (fun r m => rfl)
  let _ : Module.Finite k[G] P.obj := (finiteProjectiveModules_iff.mp P.property).1
  let _ : Module.Finite k P.obj := Module.Finite.trans k[G] P.obj
  let _ : Module.Finite k[G]
      ((Representation.ofModule' (k := k) (G := G) P.obj).asModule) :=
    Module.Finite.equiv
      (Representation.ofModule'AsModuleEquiv (k := k) (G := G) P.obj).symm
  have hP : (ExactK0.of (⟨P.obj, (ModuleCat.isFG_iff P.obj).mpr
        (finiteProjectiveModules_iff.mp P.property).1⟩ : FGModuleCat.{u} k[G]) :
        ExactK0.{u} (finiteModulesExactStructure k[G])) =
      ExactK0.of (FGModuleCat.of k[G]
        ((Representation.ofModule' (k := k) (G := G) P.obj).asModule)) :=
    ExactK0.of_congr (ObjectProperty.isoMk _
      (Representation.ofModule'AsModuleEquiv (k := k) (G := G) P.obj).symm.toModuleIso)
  rw [hP, groupAlgebraBaseChangeK0_of_asModule]
  refine ExactK0.of_congr (ObjectProperty.isoMk _ ?_)
  rw [RingHom.finiteProjectiveModulesExtendScalars_obj_obj]
  exact (balancedExtensionMonoidAlgebraEquiv K).symm.toModuleIso

/-- **The Cartan map of a group algebra commutes with extension of scalars.** For a class
`x` of `K₀(proj k[G])`, extending scalars to `K` and then applying the Cartan map of `K[G]`
agrees with applying the Cartan map of `k[G]` and then extending scalars on `G₀`. -/
theorem cartanMap_groupAlgebraBaseChangeK0
    (x : ExactK0.{u} (finiteProjectiveModulesExactStructure k[G])) :
    groupAlgebraBaseChangeK0 K (cartanMap k[G] x) =
      cartanMap K[G]
        ((MonoidAlgebra.mapRingHom G (algebraMap k K)).finiteProjectiveModulesK0Extend x) :=
  DFunLike.congr_fun (groupAlgebraBaseChangeK0_comp_cartanMap K) x

end CartanCommute

end TauCeti
