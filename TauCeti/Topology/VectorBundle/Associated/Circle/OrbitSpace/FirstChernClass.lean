/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.GroupAction.Quotient
public import TauCeti.Topology.VectorBundle.Associated.Circle.Character
public import TauCeti.Topology.VectorBundle.Associated.Circle.OrbitSpace.Bundle
import TauCeti.Topology.FiberBundle.Principal.Prod

/-!
# The first Chern class of a character over an orbit space

Let a compact group `G` act continuously on a normal Hausdorff space `X`, and let `χ : G → U(1)` be
a continuous character which is trivial on every stabilizer. Then `X ×_χ U(1)` is a principal circle
bundle over the orbit space `X ⧸ G` (`TauCeti.OrbitCircle.principalBundle`), whether or not the
action is free. This file defines the first Chern class of the line bundle `X ×_χ ℂ` associated with
it,

`c₁(X, χ) ∈ H²(X ⧸ G; ℤ)`,

and proves the properties which determine it in practice.

* It is the class of *every* circle bundle `Q` over `X ⧸ G` with a continuous map `φ : X → Q` over
  the orbit projection and `φ(g • x) = φ(x) · χ(g)⁻¹`
  (`TauCeti.OrbitCircle.firstChernClass_eq_of_equivariant`).
* Let `P → B` be a principal `G`-bundle with a continuous equivariant map `P → X`. Then the induced
  map `f : B → X ⧸ G` pulls `c₁(X, χ)` back to the first Chern class of the line `P ×_χ ℂ`
  (`TauCeti.OrbitCircle.singularCohomologyMap_firstChernClass_eq_characterFirstChernClass`). For
  `P = N × X` with `G` acting freely on `N` this compares `c₁(X, χ)` with the equivariant first
  Chern class, read on the Borel model `(N × X) ⧸ G`.
* It is multiplicative in the character and natural in `X`.

A character which is only torsion on the stabilizers has a first Chern class with rational
coefficients, `TauCeti.OrbitCircle.rationalFirstChernClass`.

## Main definitions and results

* `TauCeti.OrbitCircle.firstChernClass`: the first Chern class of the line of `χ` over `X ⧸ G`.
* `TauCeti.OrbitCircle.firstChernClass_eq_characterFirstChernClass`: it is the class of the identity
  character of the principal circle bundle `X ×_χ U(1)`.
* `TauCeti.OrbitCircle.firstChernClass_mul`, `TauCeti.OrbitCircle.firstChernClass_one`,
  `TauCeti.OrbitCircle.firstChernClass_pow`, `TauCeti.OrbitCircle.firstChernClass_inv`: its
  dependence on `χ`.
* `TauCeti.OrbitCircle.singularCohomologyMap_firstChernClass`: naturality in `X`.

## References

* M. F. Atiyah and R. Bott, *The moment map and equivariant cohomology*, Topology 23 (1984), 1–28.
* A. Adem, J. Leida and Y. Ruan, *Orbifolds and Stringy Topology*, Cambridge Tracts in Mathematics
  171, Cambridge University Press, 2007, Chapter 2 (orbifold bundles and their classes).
-/

public section

noncomputable section

open Bundle Module MulAction MulOpposite

namespace TauCeti

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {X : Type} [TopologicalSpace X] [NormalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  {χ ψ : G →ₜ* Circle}

namespace OrbitCircle

/-- **The first Chern class of a character over an orbit space.** For a character `χ` trivial on the
stabilizers of `X`, this is the first Chern class in `H²(X ⧸ G; ℤ)` of the line bundle associated
with the principal circle bundle `X ×_χ U(1)`, that is, of the quotient of `X × ℂ` by
`(x, w) ∼ (g • x, χ(g) w)`. -/
def firstChernClass (hχ : ∀ x : X, ∀ s ∈ stabilizer G x, χ s = 1) :
    (TopCat.of (orbitRel.Quotient G X)).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2 :=
  letI := fiberBundle hχ
  haveI := principalBundle hχ
  lineFirstChernClass ℂ (AssociatedBundle Circle (Fiber X χ) ℂ) (finrank_self ℂ)

/-- The first Chern class of `χ` over the orbit space is the class of the identity character of the
principal circle bundle `X ×_χ U(1)`. -/
theorem firstChernClass_eq_characterFirstChernClass
    (hχ : ∀ x : X, ∀ s ∈ stabilizer G x, χ s = 1) :
    letI := fiberBundle hχ
    haveI := principalBundle hχ
    firstChernClass hχ =
      PrincipalBundle.characterFirstChernClass (Fiber X χ) (ContinuousMonoidHom.id Circle) :=
  letI := fiberBundle hχ
  haveI := principalBundle hχ
  (PrincipalBundle.characterFirstChernClass_id (Fiber X χ)).symm

/-- The first Chern class over the orbit space depends only on the character. -/
theorem firstChernClass_congr (e : χ = ψ) (hχ : ∀ x : X, ∀ s ∈ stabilizer G x, χ s = 1)
    (hψ : ∀ x : X, ∀ s ∈ stabilizer G x, ψ s = 1) : firstChernClass hχ = firstChernClass hψ := by
  subst e
  rfl

/-- **Circle bundles with a map of weight `χ` have the class of `χ`.** Let `Q` be a principal circle
bundle over `X ⧸ G` with a continuous map `φ : X → Q` over the orbit projection such that
`φ(g • x) = φ(x) · χ(g)⁻¹`. Then `Q` has the first Chern class of the line of `χ`. -/
theorem firstChernClass_eq_of_equivariant (hχ : ∀ x : X, ∀ s ∈ stabilizer G x, χ s = 1)
    (Q : orbitRel.Quotient G X → Type) [TopologicalSpace (TotalSpace Circle Q)]
    [∀ q, TopologicalSpace (Q q)] [FiberBundle Circle Q] [∀ q, MulAction Circleᵐᵒᵖ (Q q)]
    [PrincipalBundle Circle Q] {φ : X → TotalSpace Circle Q} (hφ : Continuous φ)
    (hφp : ∀ x, (φ x).proj = Quotient.mk _ x) (hφχ : ∀ (g : G) x, φ (g • x) = op (χ g)⁻¹ • φ x) :
    firstChernClass hχ =
      lineFirstChernClass ℂ (AssociatedBundle Circle Q ℂ) (finrank_self ℂ) := by
  let := fiberBundle hχ
  have := principalBundle hχ
  -- The map `[x, w] ↦ φ(x) · w` of circle bundles over the orbit space.
  let Φ : OrbitCircle X χ → TotalSpace Circle Q := lift (fun x w ↦ op w • φ x) fun g x w ↦ by
    rw [hφχ, smul_smul, ← op_mul, inv_mul_cancel_left]
  have hΦ : Continuous Φ := by
    refine isOpenQuotientMap_mk.isQuotientMap.continuous_iff.2 ?_
    simp only [Function.comp_def, Φ, lift_mk]
    exact (continuous_op.comp continuous_snd).smul (hφ.comp continuous_fst)
  rw [firstChernClass_eq_characterFirstChernClass,
    PrincipalBundle.characterFirstChernClass_eq_singularCohomologyMap_of_equivariant (Fiber X χ) Q
      (ContinuousMonoidHom.id Circle) (ContinuousMap.id _)
      (Φ := Φ ∘ MapFiber.totalSpaceHomeomorph Circle proj)
      (hΦ.comp (Homeomorph.continuous _)) ?_ ?_,
    TopCat.ofHom_id, TopCat.singularCohomologyMap_id, ModuleCat.id_apply,
    PrincipalBundle.characterFirstChernClass_id]
  · rintro c ⟨q, z, rfl⟩
    induction z using ind with
    | h x w =>
      simp only [Function.comp_apply, MapFiber.totalSpaceHomeomorph_apply, TotalSpace.smul_mk,
        MapFiber.coe_smul proj_smul, op_smul_mk, Φ, lift_mk, op_mul, mul_smul]
  · rintro ⟨q, z, rfl⟩
    induction z using ind with
    | h x w =>
      simp only [Function.comp_apply, MapFiber.totalSpaceHomeomorph_apply, Φ, lift_mk,
        ContinuousMap.id_apply, proj_mk, ← hφp, TotalSpace.proj_smul]

/-- **The first Chern class pulls back to the character class of a principal bundle.** Let `P` be a
principal `G`-bundle over `B`, let `F : P → X` be continuous with `F(p · g) = g⁻¹ • F(p)`, and let
`f : B → X ⧸ G` be the map it induces. Then `f` pulls the first Chern class of the line of `χ` over
`X ⧸ G` back to that of the associated line `P ×_χ ℂ`. -/
theorem singularCohomologyMap_firstChernClass_eq_characterFirstChernClass
    (hχ : ∀ x : X, ∀ s ∈ stabilizer G x, χ s = 1) {B : Type} [TopologicalSpace B]
    (P : B → Type) [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
    [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
    (f : C(B, orbitRel.Quotient G X)) {F : TotalSpace G P → X} (hF : Continuous F)
    (hFG : ∀ (g : G) p, F (op g • p) = g⁻¹ • F p) (hFf : ∀ p, Quotient.mk _ (F p) = f p.proj) :
    TopCat.singularCohomologyMap (TopCat.ofHom f) 2 (firstChernClass hχ) =
      PrincipalBundle.characterFirstChernClass P χ := by
  let := fiberBundle hχ
  have := principalBundle hχ
  -- The map `p ↦ [F(p), 1]` from the fibres of `P` to those of `X ×_χ U(1)`.
  let φ (b : B) (p : P b) : Fiber X χ (f b) :=
    ⟨mk χ (F ⟨b, p⟩) 1, (proj_mk _ _).trans (hFf ⟨b, p⟩)⟩
  have hφ (b : B) (p : P b) : (φ b p).val = mk χ (F ⟨b, p⟩) 1 := rfl
  rw [firstChernClass_eq_characterFirstChernClass]
  refine PrincipalBundle.singularCohomologyMap_characterFirstChernClass_of_equivariant P
    (Fiber X χ) (φ := φ) (θ := χ) (fun b p g ↦ ?_) (fun _ ↦ rfl) ?_
  · refine Subtype.ext ?_
    have h : F ⟨b, op g • p⟩ = g⁻¹ • F ⟨b, p⟩ := hFG g ⟨b, p⟩
    rw [MapFiber.coe_smul proj_smul, hφ, hφ, h, mk_smul_left, op_smul_mk, map_inv, inv_inv, one_mul,
      mul_one]
  · exact hF.totalSpaceMk_orbitCircle continuous_const fun p ↦ hφ p.proj p.snd

omit [TopologicalSpace X] [IsTopologicalGroup G] [CompactSpace G] [NormalSpace X] [T2Space X]
  [ContinuousSMul G X] in
variable (χ ψ) in
/-- The map `x ↦ ([x, 1], [x, 1])` to the fibre product of the circle bundles of `χ` and `ψ`
satisfies `(g • x) ↦ ([x, 1], [x, 1]) · (χ(g)⁻¹, ψ(g)⁻¹)`. -/
private theorem totalSpaceMk_fiberProdMk_smul (g : G) (x : X) :
    TotalSpace.mk' (Circle × Circle) (E := PrincipalBundle.FiberProd (Fiber X χ) (Fiber X ψ))
        (Quotient.mk _ (g • x)) (.mk (fiberMk χ (g • x) 1) (fiberMk ψ (g • x) 1)) =
      op ((χ g)⁻¹, (ψ g)⁻¹) •
        TotalSpace.mk' (Circle × Circle) (Quotient.mk _ x)
          (.mk (fiberMk χ x 1) (fiberMk ψ x 1)) := by
  have key (q : orbitRel.Quotient G X) (hq : q = Quotient.mk _ x) (a : Fiber X χ q)
      (b : Fiber X ψ q) (ha : a.val = op (χ g)⁻¹ • mk χ x 1)
      (hb : b.val = op (ψ g)⁻¹ • mk ψ x 1) :
      TotalSpace.mk' (Circle × Circle)
          (E := PrincipalBundle.FiberProd (Fiber X χ) (Fiber X ψ)) q (.mk a b) =
        op ((χ g)⁻¹, (ψ g)⁻¹) •
          TotalSpace.mk' (Circle × Circle) (Quotient.mk _ x)
            (.mk (fiberMk χ x 1) (fiberMk ψ x 1)) := by
    subst hq
    rw [TotalSpace.smul_mk, PrincipalBundle.FiberProd.op_smul_mk]
    congr 2 <;> exact Subtype.ext (by simp [ha, hb])
  exact key _ orbitRel.Quotient.quotient_smul_eq _ _
    (by rw [coe_fiberMk, mk_smul_left, op_smul_mk, one_mul, mul_one])
    (by rw [coe_fiberMk, mk_smul_left, op_smul_mk, one_mul, mul_one])

/-- **Multiplicativity.** The line over the orbit space of the product of two characters trivial on
the stabilizers has the sum of their first Chern classes. -/
theorem firstChernClass_mul (hχ : ∀ x : X, ∀ s ∈ stabilizer G x, χ s = 1)
    (hψ : ∀ x : X, ∀ s ∈ stabilizer G x, ψ s = 1)
    (hχψ : ∀ x : X, ∀ s ∈ stabilizer G x, (χ * ψ) s = 1) :
    firstChernClass hχψ = firstChernClass hχ + firstChernClass hψ := by
  let := fiberBundle hχ
  have := principalBundle hχ
  let := fiberBundle hψ
  have := principalBundle hψ
  let P := PrincipalBundle.FiberProd (Fiber X χ) (Fiber X ψ)
  let p₁ : Circle × Circle →ₜ* Circle := ContinuousMonoidHom.fst Circle Circle
  let p₂ : Circle × Circle →ₜ* Circle := ContinuousMonoidHom.snd Circle Circle
  let m : Circle × Circle →ₜ* Circle := p₁ * p₂
  have h₁ : PrincipalBundle.characterFirstChernClass P p₁ = firstChernClass hχ :=
    (PrincipalBundle.characterFirstChernClass_comp_of_equivariant P (Fiber X χ) p₁
      (ContinuousMonoidHom.id Circle) (fun _ z ↦ z.fst) (fun _ _ _ ↦ rfl)
      PrincipalBundle.FiberProd.continuous_totalSpaceMk_fst).trans
        (firstChernClass_eq_characterFirstChernClass hχ).symm
  have h₂ : PrincipalBundle.characterFirstChernClass P p₂ = firstChernClass hψ :=
    (PrincipalBundle.characterFirstChernClass_comp_of_equivariant P (Fiber X ψ) p₂
      (ContinuousMonoidHom.id Circle) (fun _ z ↦ z.snd) (fun _ _ _ ↦ rfl)
      PrincipalBundle.FiberProd.continuous_totalSpaceMk_snd).trans
        (firstChernClass_eq_characterFirstChernClass hψ).symm
  let j (x : X) : P (Quotient.mk _ x) := .mk (fiberMk χ x 1) (fiberMk ψ x 1)
  have hjc : Continuous fun x ↦ TotalSpace.mk' (Circle × Circle) (Quotient.mk _ x) (j x) := by
    refine .totalSpaceMk_fiberProdMk ?_ ?_ <;>
    exact continuous_id.totalSpaceMk_orbitCircle continuous_const fun _ ↦ coe_fiberMk _ 1
  rw [firstChernClass_eq_of_equivariant hχψ
    (PrincipalBundle.Extend P (m : Circle × Circle →* Circle) (map_continuous m))
    (φ := fun x ↦ ⟨Quotient.mk _ x, PrincipalBundle.Extend.inl _ (map_continuous m) (j x)⟩)
    ((PrincipalBundle.Extend.continuous_inl P _ (map_continuous m)).comp hjc) (fun _ ↦ rfl) ?_,
    ← PrincipalBundle.characterFirstChernClass_eq_extend,
    PrincipalBundle.characterFirstChernClass_mul, h₁, h₂]
  intro g x
  have h := congrArg (fun z : TotalSpace (Circle × Circle) P ↦ TotalSpace.mk' Circle z.proj
    (PrincipalBundle.Extend.inl (m : Circle × Circle →* Circle) (map_continuous m) z.snd))
    (totalSpaceMk_fiberProdMk_smul χ ψ g x)
  refine h.trans ?_
  simp only [TotalSpace.smul_mk, PrincipalBundle.Extend.inl_smul]
  congr 3
  simp [m, p₁, p₂, mul_comm]

/-- The line of the trivial character over the orbit space has first Chern class zero. -/
@[simp]
theorem firstChernClass_one (h : ∀ x : X, ∀ s ∈ stabilizer G x, (1 : G →ₜ* Circle) s = 1) :
    firstChernClass h = 0 := by
  have h' := firstChernClass_mul h h (by simp)
  simp only [mul_one] at h'
  exact left_eq_add.1 h'

/-- The `n`-th power of a character trivial on the stabilizers has a line over the orbit space of
`n` times its first Chern class. -/
theorem firstChernClass_pow (hχ : ∀ x : X, ∀ s ∈ stabilizer G x, χ s = 1) (n : ℕ)
    (hχn : ∀ x : X, ∀ s ∈ stabilizer G x, (χ ^ n) s = 1) :
    firstChernClass hχn = n • firstChernClass hχ := by
  induction n with
  | zero => simp only [pow_zero, firstChernClass_one, zero_smul]
  | succ n ih =>
    have h (x : X) (s : G) (hs : s ∈ stabilizer G x) : (χ ^ n) s = 1 := by
      rw [pow_apply, hχ x s hs, one_pow]
    simp only [pow_succ, succ_nsmul, firstChernClass_mul h hχ, ih h]

/-- If `χᵐ` and `χⁿ` are trivial on the stabilizers, then `m c₁(X, χⁿ) = n c₁(X, χᵐ)`: both are the
first Chern class of the line of `χᵐⁿ`. -/
theorem nsmul_firstChernClass_pow_comm {m n : ℕ}
    (hm : ∀ x : X, ∀ s ∈ stabilizer G x, (χ ^ m) s = 1)
    (hn : ∀ x : X, ∀ s ∈ stabilizer G x, (χ ^ n) s = 1) :
    m • firstChernClass hn = n • firstChernClass hm := by
  have hnm (x : X) (s : G) (hs : s ∈ stabilizer G x) : ((χ ^ n) ^ m) s = 1 := by
    rw [pow_apply, hn x s hs, one_pow]
  have hmn (x : X) (s : G) (hs : s ∈ stabilizer G x) : ((χ ^ m) ^ n) s = 1 := by
    rw [pow_apply, hm x s hs, one_pow]
  rw [← firstChernClass_pow hn m hnm, firstChernClass_congr (pow_right_comm χ n m) hnm hmn,
    firstChernClass_pow hm n hmn]

/-- The line of the inverse character over the orbit space has the negative first Chern class. -/
theorem firstChernClass_inv (hχ : ∀ x : X, ∀ s ∈ stabilizer G x, χ s = 1)
    (hχi : ∀ x : X, ∀ s ∈ stabilizer G x, χ⁻¹ s = 1) :
    firstChernClass hχi = -firstChernClass hχ := by
  rw [eq_neg_iff_add_eq_zero, ← firstChernClass_mul hχi hχ (by simp)]
  simp only [inv_mul_cancel, firstChernClass_one]

/-- **Naturality.** The first Chern class of the line of `χ` over `X ⧸ G` pulls back, along the map
of orbit spaces induced by a continuous equivariant map `a : Y → X`, to that of the line of `χ`
over `Y ⧸ G`. -/
theorem singularCohomologyMap_firstChernClass {Y : Type} [TopologicalSpace Y] [NormalSpace Y]
    [T2Space Y] [MulAction G Y] [ContinuousSMul G Y] (a : Y →[G] X) (ha : Continuous a)
    (hχ : ∀ x : X, ∀ s ∈ stabilizer G x, χ s = 1) (hχY : ∀ y : Y, ∀ s ∈ stabilizer G y, χ s = 1) :
    TopCat.singularCohomologyMap (TopCat.ofHom ⟨_, a.continuous_orbitRelQuotientMap ha⟩) 2
      (firstChernClass hχ) = firstChernClass hχY := by
  let := fiberBundle hχ
  have := principalBundle hχ
  let := fiberBundle hχY
  have := principalBundle hχY
  -- The map `[y, w] ↦ [a y, w]` of circle bundles.
  let Φ : OrbitCircle Y χ → OrbitCircle X χ := lift (fun y w ↦ mk χ (a y) w) fun g y w ↦ by
    rw [map_smul, mk_smul]
  have hΦ : Continuous Φ := by
    refine isOpenQuotientMap_mk.isQuotientMap.continuous_iff.2 ?_
    simp only [Function.comp_def, Φ, lift_mk]
    exact isOpenQuotientMap_mk.continuous.comp (ha.prodMap continuous_id)
  have hΦp (z : OrbitCircle Y χ) : proj (Φ z) = a.orbitRelQuotientMap (proj z) := by
    induction z using ind with
    | h y w => simp only [Φ, lift_mk, proj_mk, a.orbitRelQuotientMap_mk]
  rw [firstChernClass_eq_characterFirstChernClass, firstChernClass_eq_characterFirstChernClass]
  refine PrincipalBundle.singularCohomologyMap_characterFirstChernClass_of_equivariant
    (Fiber Y χ) (Fiber X χ) (θ := ContinuousMonoidHom.id Circle)
    (φ := fun q z ↦ ⟨Φ z.val, (hΦp z.val).trans (congrArg _ z.property)⟩) (fun q z c ↦ ?_)
    (fun _ ↦ rfl) ?_
  · refine Subtype.ext ?_
    simp only [MapFiber.coe_smul proj_smul]
    generalize z.val = z
    induction z using ind with
    | h y w => simp only [Φ, op_smul_mk, lift_mk, ContinuousMonoidHom.coe_id, id_eq]
  · refine (MapFiber.totalSpaceHomeomorph Circle proj).isInducing.continuous_iff.2 ?_
    exact (hΦ.comp (MapFiber.totalSpaceHomeomorph Circle proj).continuous).congr fun z ↦ by
      simp only [Function.comp_apply, MapFiber.totalSpaceHomeomorph_apply]

end OrbitCircle
end TauCeti
