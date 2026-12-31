/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.Comparison
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Cohomology
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Inhomogeneous
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Algebra
import TauCeti.Data.Fin.PartialProd

/-!
# The comparison of continuous cochains preserves cup products

Evaluating the Alexander–Whitney cup product of the coinduced resolution at a tuple
`(x₀, …, xₘ₊ₙ)` pairs the first cochain at `(x₀, …, xₘ)` with the second at
`(xₘ, …, xₘ₊ₙ)`.
Restricting to the partial products `(1, g₀, g₀ g₁, …)` and using invariance of the second
homogeneous cochain gives the translated cup product of inhomogeneous cochains.

Consequently, dehomogenization `TopRep.homogeneousCochainsLinearEquiv` and the identification of
the cohomology of continuous inhomogeneous cochains with continuous cohomology carry cup products to
cup products, for every equivariant continuous bilinear pairing of topological representations.
For a discrete `G`-algebra this is the inhomogeneous cup product `ContinuousMap.inhomogeneousCup`.

## Main results

* `TauCeti.TopPairing.resolutionEval_resolutionCup`: evaluation of the Alexander–Whitney cup
  product at a tuple.
* `TauCeti.TopPairing.homogeneousCochainsLinearEquiv_cupCochain`: dehomogenization of a cup product.
* `TauCeti.TopPairing.resolutionCup_homogenization`: homogenization preserves cup products, with no
  local compactness assumption.
* `TauCeti.TopPairing.continuousInhomogeneousCochainsHomologyIso_hom_cup`: the comparison on
  cohomology preserves cup products.

## References

* K. S. Brown, *Cohomology of Groups*, GTM 87, Springer (1982), Chapter V, §3.
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter I, §4.
-/

public section

namespace TauCeti.TopPairing

open CategoryTheory TopRep

universe u v w

variable {R : Type u} [CommRing R] [TopologicalSpace R]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {X Y Z : TopRep.{max v w} R G} (P : TopPairing X Y Z)

/-- Evaluating the pointwise pairing of a coefficient with an element of the coinduced resolution
pairs the coefficient with the evaluated element. -/
theorem resolutionEval_pointwise (n : ℕ) (a : X.V) (F : (resolutionX Y n).V) (x : Fin n → G) :
    resolutionEval Z n (P.pointwise n n rfl (a, F)) x = P.bil a (resolutionEval Y n F x) := by
  induction n with
  | zero =>
    rw [resolutionEval_zero_apply, resolutionEval_zero_apply, pointwise_zero_apply]
  | succ n ih =>
    rw [resolutionEval_succ_apply, resolutionEval_succ_apply]
    exact (congrArg (fun t ↦ resolutionEval Z n t (Fin.tail x))
      (P.pointwise_succ_apply rfl a F (x 0))).trans (ih (F (x 0)) (Fin.tail x))

/-- **Evaluation of the Alexander–Whitney cup product.** At a tuple `(x₀, …, xₖ)`, the cup
product of an `m`-cochain and an `n`-cochain pairs the first cochain at `(x₀, …, xₘ)` with the
second at `(xₘ, …, xₘ₊ₙ)`. -/
theorem resolutionEval_resolutionCup (m n k : ℕ) (hk : k = n + m)
    (a : (resolutionX X (m + 1)).V) (b : (resolutionX Y (n + 1)).V) (x : Fin (k + 1) → G) :
    resolutionEval Z (k + 1) (P.resolutionCup m n k hk (a, b)) x =
      P.bil (resolutionEval X (m + 1) a fun i ↦ x ⟨i, by have := i.isLt; omega⟩)
        (resolutionEval Y (n + 1) b fun j ↦ x ⟨m + j, by have := j.isLt; omega⟩) := by
  induction m generalizing k with
  | zero =>
    obtain rfl : k = n := by omega
    rw [resolutionEval_succ_apply, resolutionEval_succ_apply X 0 a, resolutionEval_zero_apply,
      resolutionEval_succ_apply Y k b]
    refine (congrArg (fun t ↦ resolutionEval Z k t (Fin.tail x))
      (P.resolutionCup_zero_apply hk a b (x 0))).trans ?_
    rw [P.resolutionEval_pointwise]
    apply congrArg₂ (fun u v ↦ P.bil u v)
    · simp
    · apply congrArg₂
        (fun (F : (resolutionX Y k).V) (y : Fin k → G) ↦ resolutionEval Y k F y)
      · simp
      · funext i
        simp [Fin.tail_def]
  | succ m ih =>
    obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
    rw [resolutionEval_succ_apply, resolutionEval_succ_apply X (m + 1) a]
    refine (congrArg (fun t ↦ resolutionEval Z (l + 1) t (Fin.tail x))
      (P.resolutionCup_succ_apply hk a b (x 0))).trans ?_
    refine (ih l (by omega) (a (x 0)) (Fin.tail x)).trans ?_
    apply congrArg₂ (fun u v ↦ P.bil u v)
    · refine congrArg (resolutionEval X (m + 1) _) ?_
      funext i
      simp only [Fin.tail_def]
      congr 1
    · apply congrArg (resolutionEval Y (n + 1) b)
      funext j
      apply congrArg x
      apply Fin.ext
      simp only [Fin.val_succ]
      omega

/-- **Dehomogenization preserves cup products.** The dehomogenization of the Alexander–Whitney cup
product of two homogeneous cochains is the translated cup product of their dehomogenizations. -/
theorem homogeneousCochainsLinearEquiv_cupCochain [LocallyCompactSpace G]
    (hX : Continuous fun p : G × X.V ↦ X.ρ p.1 p.2)
    (hY : Continuous fun p : G × Y.V ↦ Y.ρ p.1 p.2)
    (hZ : Continuous fun p : G × Z.V ↦ Z.ρ p.1 p.2)
    (m n : ℕ) (a : (homogeneousCochains X).X m) (b : (homogeneousCochains Y).X n)
    (g : Fin (m + n) → G) :
    homogeneousCochainsLinearEquiv Z hZ (m + n) (P.cupCochain m n a b) g =
      P.bil (homogeneousCochainsLinearEquiv X hX m a (g ∘ Fin.castAdd n))
        (Y.ρ (List.ofFn (g ∘ Fin.castAdd n)).prod
          (homogeneousCochainsLinearEquiv Y hY n b (g ∘ Fin.natAdd m))) := by
  simp only [homogeneousCochainsLinearEquiv_apply]
  rw [coe_cupCochain, resolutionCupPairing_apply]
  refine (P.resolutionEval_resolutionCup m n (m + n) (Nat.add_comm m n) a.val b.val
    (Fin.partialProd g)).trans ?_
  apply congrArg₂ (fun u v ↦ P.bil u v)
  · apply congrArg (resolutionEval X (m + 1) a.val)
    funext i
    exact Fin.partialProd_comp_castAdd g i
  · rw [← resolutionEval_mul_left_of_forall_ρ_eq b.property]
    apply congrArg (resolutionEval Y (n + 1) b.val)
    funext j
    exact Fin.partialProd_comp_natAdd g j

/-- **Homogenization preserves cup products.** If a continuous inhomogeneous cochain `c` is the
translated cup product of `f` and `g` under `P`, its homogeneous partner is the Alexander–Whitney
cup product of the homogeneous partners of `f` and `g`. -/
theorem resolutionCup_homogenization
    (hX : Continuous fun p : G × X.V ↦ X.ρ p.1 p.2)
    (hY : Continuous fun p : G × Y.V ↦ Y.ρ p.1 p.2)
    (hZ : Continuous fun p : G × Z.V ↦ Z.ρ p.1 p.2)
    {m n : ℕ} (f : C(Fin m → G, X.V)) (g : C(Fin n → G, Y.V))
    (c : C(Fin (m + n) → G, Z.V))
    (hc : ∀ y : Fin (m + n) → G,
      c y = P.bil (f (y ∘ Fin.castAdd n))
        (Y.ρ (List.ofFn (y ∘ Fin.castAdd n)).prod (g (y ∘ Fin.natAdd m)))) :
    P.resolutionCup m n (m + n) (Nat.add_comm m n)
        (homogenization X hX m f, homogenization Y hY n g) =
      homogenization Z hZ (m + n) c := by
  apply resolutionEval_injective Z (m + n + 1)
  funext x
  refine (P.resolutionEval_resolutionCup m n (m + n) (Nat.add_comm m n)
    (homogenization X hX m f) (homogenization Y hY n g) x).trans ?_
  rw [resolutionEval_homogenization, resolutionEval_homogenization,
    resolutionEval_homogenization, hc, ← P.equivariant]
  have hprod :
      (List.ofFn ((fun i : Fin (m + n) ↦ (x i.castSucc)⁻¹ * x i.succ) ∘
        Fin.castAdd n)).prod =
        (x 0)⁻¹ * x ⟨m, by omega⟩ := by
    rw [← Fin.partialProd_last_eq_prod_ofFn, ← Fin.partialProd_comp_castAdd]
    have h := congrFun (Fin.partialProd_left_inv x) ⟨m, by omega⟩
    simp only [Pi.smul_apply, smul_eq_mul] at h
    rw [← h, inv_mul_cancel_left]
    exact congrArg _ (Fin.ext (Fin.val_last m))
  apply congrArg₂ (fun u v ↦ P.bil u v)
  · apply congrArg₂ (fun (z : G) (y : Fin m → G) ↦ X.ρ z (f y))
    · simp
    · funext i
      -- The indices agree definitionally: both are the successive indices in the first block.
      rfl
  · rw [hprod, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]
    apply congrArg₂ (fun (z : G) (y : Fin n → G) ↦ Y.ρ z (g y))
    · simp
    · funext i
      -- The indices agree definitionally: both are successive indices after position m.
      rfl

/-- **The comparison on cohomology preserves cup products.** Let `za`, `zb` and `zc` be continuous
inhomogeneous cocycles such that `zc` is the translated cup product of `za` and `zb`. Under the
identification with continuous cohomology, the class of `zc` is the cup product of the classes of
`za` and `zb`. -/
theorem continuousInhomogeneousCochainsHomologyIso_hom_cup [LocallyCompactSpace G]
    (hX : Continuous fun p : G × X.V ↦ X.ρ p.1 p.2)
    (hY : Continuous fun p : G × Y.V ↦ Y.ρ p.1 p.2)
    (hZ : Continuous fun p : G × Z.V ↦ Z.ρ p.1 p.2)
    {m n : ℕ} (za : (continuousInhomogeneousCochains X hX).cycles m)
    (zb : (continuousInhomogeneousCochains Y hY).cycles n)
    (zc : (continuousInhomogeneousCochains Z hZ).cycles (m + n))
    (hc : ∀ y : Fin (m + n) → G,
      ((continuousInhomogeneousCochains Z hZ).iCycles (m + n)).hom zc y =
        P.bil (((continuousInhomogeneousCochains X hX).iCycles m).hom za (y ∘ Fin.castAdd n))
          (Y.ρ (List.ofFn (y ∘ Fin.castAdd n)).prod
            (((continuousInhomogeneousCochains Y hY).iCycles n).hom zb (y ∘ Fin.natAdd m)))) :
    (continuousInhomogeneousCochainsHomologyIso Z hZ (m + n)).hom
        (((continuousInhomogeneousCochains Z hZ).homologyπ (m + n)).hom zc) =
      P.cup m n
        ((continuousInhomogeneousCochainsHomologyIso X hX m).hom
          (((continuousInhomogeneousCochains X hX).homologyπ m).hom za))
        ((continuousInhomogeneousCochainsHomologyIso Y hY n).hom
          (((continuousInhomogeneousCochains Y hY).homologyπ n).hom zb)) := by
  -- Transport an inhomogeneous cocycle to a homogeneous one and record both its class and its
  -- dehomogenization.
  have lift : ∀ (W : TopRep.{max v w} R G)
      (hW : Continuous fun p : G × W.V ↦ W.ρ p.1 p.2) (q : ℕ)
      (z : (continuousInhomogeneousCochains W hW).cycles q),
      ∃ w : ContinuousCohomology.cocycles W q,
        homogeneousCochainsLinearEquiv W hW q ((homogeneousCochains W).iCycles q w) =
          ((continuousInhomogeneousCochains W hW).iCycles q).hom z := by
    intro W hW q z
    let e := ((homogeneousCochains W).sc q).mapCyclesIso
      (forget₂ (TopModuleCat R) (ModuleCat R))
    let z' := (HomologicalComplex.cyclesMap (continuousInhomogeneousCochainsIso W hW).hom q).hom z
    have hw : ((homogeneousCochains W).iCycles q).hom (e.hom z') =
        (homogeneousCochainsLinearEquiv W hW q).symm
          (((continuousInhomogeneousCochains W hW).iCycles q).hom z) := by
      calc
        ((homogeneousCochains W).iCycles q).hom (e.hom z') =
            ((((forget₂ (TopModuleCat R) (ModuleCat R)).mapHomologicalComplex _).obj
              (homogeneousCochains W)).iCycles q).hom (e.inv (e.hom z')) :=
          (ConcreteCategory.congr_hom (ShortComplex.mapCyclesIso_inv_comp_iCycles
            ((homogeneousCochains W).sc q) (forget₂ (TopModuleCat R) (ModuleCat R)))
              (e.hom z')).symm
        _ = ((((forget₂ (TopModuleCat R) (ModuleCat R)).mapHomologicalComplex _).obj
              (homogeneousCochains W)).iCycles q).hom z' := by
          rw [Iso.hom_inv_id_apply]
        _ = _ := by
          refine (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i _ q) z).trans ?_
          exact continuousInhomogeneousCochainsIso_hom_f_apply hW q _
    exact ⟨e.hom z', by rw [hw, LinearEquiv.apply_symm_apply]⟩
  obtain ⟨wa, ha⟩ := lift X hX m za
  obtain ⟨wb, hb⟩ := lift Y hY n zb
  rw [continuousInhomogeneousCochainsHomologyIso_hom_homologyπ hX m za wa ha.symm,
    continuousInhomogeneousCochainsHomologyIso_hom_homologyπ hY n zb wb hb.symm,
    P.cup_π]
  apply continuousInhomogeneousCochainsHomologyIso_hom_homologyπ hZ (m + n) zc
  ext y
  rw [iCycles_cupCocycles, P.homogeneousCochainsLinearEquiv_cupCochain hX hY hZ, ha, hb, hc]

section DiscreteAlgebra

variable {A : Type (max v w)} [Ring A] [Algebra R A] [TopologicalSpace A] [DiscreteTopology A]
  [MulSemiringAction G A] [SMulCommClass G R A] [ContinuousSMul R A] [ContinuousSMul G A]
  [LocallyCompactSpace G]

omit [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousSMul G A] [LocallyCompactSpace G] in
/-- A pairing identity for multiplication in a discrete algebra: replacing the two arguments by
corresponding elements of the algebra turns the pairing into the translated product. -/
private theorem ofDiscreteModuleMulPairing_bil_eq_mul
    (u : (ofDiscreteModule R G A).V) (v : (ofDiscreteModule R G A).V)
    (u' v' : A) (z : G) (hu : u' = u) (hv : v' = v) :
    (ofDiscreteModuleMulPairing R G A).bil u ((ofDiscreteModule R G A).ρ z v) =
      u' * (z • v') := by
  -- The carrier of the discrete representation is semireducibly A.
  have h₁ : (ofDiscreteModuleMulPairing R G A).bil u ((ofDiscreteModule R G A).ρ z v) =
      (ofDiscreteModuleMulPairing R G A).bil u' ((ofDiscreteModule R G A).ρ z v') := by
    rw [hu, hv]
  exact h₁.trans (ofDiscreteModuleMulPairing_bil_apply R G A u' (z • v'))

/-- For a discrete `G`-algebra `A`, dehomogenization carries the Alexander–Whitney cup product
given by multiplication in `A` to the inhomogeneous cup product `ContinuousMap.inhomogeneousCup`. -/
theorem homogeneousCochainsLinearEquiv_cupCochain_ofDiscreteModuleMulPairing
    (m n : ℕ) (a : (homogeneousCochains (ofDiscreteModule R G A)).X m)
    (b : (homogeneousCochains (ofDiscreteModule R G A)).X n)
    (f : C(Fin m → G, A)) (g : C(Fin n → G, A))
    (hf : ∀ x, f x = homogeneousCochainsLinearEquiv (ofDiscreteModule R G A)
      (continuous_ofDiscreteModule_ρ G A) m a x)
    (hg : ∀ x, g x = homogeneousCochainsLinearEquiv (ofDiscreteModule R G A)
      (continuous_ofDiscreteModule_ρ G A) n b x)
    (y : Fin (m + n) → G) :
    homogeneousCochainsLinearEquiv (ofDiscreteModule R G A) (continuous_ofDiscreteModule_ρ G A)
        (m + n) ((ofDiscreteModuleMulPairing R G A).cupCochain m n a b) y =
      f.inhomogeneousCup g y := by
  refine (homogeneousCochainsLinearEquiv_cupCochain (ofDiscreteModuleMulPairing R G A)
    (continuous_ofDiscreteModule_ρ G A) (continuous_ofDiscreteModule_ρ G A)
    (continuous_ofDiscreteModule_ρ G A) m n a b y).trans ?_
  rw [ContinuousMap.inhomogeneousCup_apply]
  exact ofDiscreteModuleMulPairing_bil_eq_mul _ _ _ _ _ (hf _) (hg _)

/-- For a discrete `G`-algebra `A`, the identification of the cohomology of continuous
inhomogeneous cochains with continuous cohomology carries the inhomogeneous cup product of cocycles
to the cup product given by multiplication in `A`. -/
theorem continuousInhomogeneousCochainsHomologyIso_hom_cup_ofDiscreteModuleMulPairing
    {m n : ℕ}
    (za : (continuousInhomogeneousCochains (ofDiscreteModule R G A)
        (continuous_ofDiscreteModule_ρ G A)).cycles m)
    (zb : (continuousInhomogeneousCochains (ofDiscreteModule R G A)
        (continuous_ofDiscreteModule_ρ G A)).cycles n)
    (zc : (continuousInhomogeneousCochains (ofDiscreteModule R G A)
      (continuous_ofDiscreteModule_ρ G A)).cycles (m + n))
    (f : C(Fin m → G, A)) (g : C(Fin n → G, A))
    (hf : ∀ x, f x = ((continuousInhomogeneousCochains (ofDiscreteModule R G A)
      (continuous_ofDiscreteModule_ρ G A)).iCycles m).hom za x)
    (hg : ∀ x, g x = ((continuousInhomogeneousCochains (ofDiscreteModule R G A)
      (continuous_ofDiscreteModule_ρ G A)).iCycles n).hom zb x)
    (hc : ∀ y, ((continuousInhomogeneousCochains (ofDiscreteModule R G A)
      (continuous_ofDiscreteModule_ρ G A)).iCycles (m + n)).hom zc y = f.inhomogeneousCup g y) :
    (continuousInhomogeneousCochainsHomologyIso (ofDiscreteModule R G A)
        (continuous_ofDiscreteModule_ρ G A)
        (m + n)).hom
        (((continuousInhomogeneousCochains (ofDiscreteModule R G A)
            (continuous_ofDiscreteModule_ρ G A)).homologyπ
          (m + n)).hom zc) =
      (ofDiscreteModuleMulPairing R G A).cup m n
        ((continuousInhomogeneousCochainsHomologyIso (ofDiscreteModule R G A)
            (continuous_ofDiscreteModule_ρ G A)
          m).hom
          (((continuousInhomogeneousCochains (ofDiscreteModule R G A)
              (continuous_ofDiscreteModule_ρ G A)).homologyπ
            m).hom za))
        ((continuousInhomogeneousCochainsHomologyIso (ofDiscreteModule R G A)
            (continuous_ofDiscreteModule_ρ G A)
          n).hom
          (((continuousInhomogeneousCochains (ofDiscreteModule R G A)
              (continuous_ofDiscreteModule_ρ G A)).homologyπ
            n).hom zb)) := by
  apply continuousInhomogeneousCochainsHomologyIso_hom_cup
  intro y
  rw [hc, ContinuousMap.inhomogeneousCup_apply]
  exact (ofDiscreteModuleMulPairing_bil_eq_mul _ _ _ _ _ (hf _) (hg _)).symm

end DiscreteAlgebra

end TauCeti.TopPairing

