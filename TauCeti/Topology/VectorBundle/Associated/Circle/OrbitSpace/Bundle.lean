/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Covering.BalancedProduct.Basic
public import TauCeti.Topology.FiberBundle.MapFiber
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
import TauCeti.Topology.Algebra.GroupAction.CharacterAverage

/-!
# The circle bundle of a character over an orbit space

Let a compact group `G` act continuously on a normal Hausdorff space `X`, and let `χ : G → U(1)` be
a continuous character. The quotient

`X ×_χ U(1) = (X × U(1)) ⧸ G`, `(g • x, χ(g) w) ∼ (x, w)`,

lies over the orbit space `X ⧸ G`. Its fibre over the orbit of `x` is the quotient of `U(1)` by the
values of `χ` on the stabilizer of `x`. So when `χ` is trivial on every stabilizer, the fibres are
circles even though the action need not be free, and this file proves that `X ×_χ U(1)` is then a
principal `U(1)`-bundle over `X ⧸ G`: the unit circle bundle of the line bundle `X ×_χ ℂ`. It is
the topological form of the fact that an orbifold line bundle on which the isotropy groups act
trivially descends to the coarse space of the orbifold.

The local triviality is a slice statement for `U(1)` alone and needs neither a slice of the action
nor a Lie group. Averaging against `χ` over `G` gives a function `F : X → ℂ` with
`F (g • x) = χ(g) F(x)` which does not vanish at a given point
(`TauCeti.exists_continuous_smul_eq_mul_ne_zero_iff`), its phase `u` has the same weight, and
`[x, w] ↦ ([x], u(x)⁻¹ w)` is a trivialization over the open set of orbits on which `F` does not
vanish.

The space `X ×_χ U(1)` is the balanced product `TauCeti.BalancedProduct` of `X` with a copy of the
circle on which `G` acts through `χ`, and its fibres are those of its projection, in the sense of
`TauCeti.MapFiber`.

## Main definitions and results

* `TauCeti.CharacterCircle`: the unit circle with `G` acting through `χ`.
* `TauCeti.OrbitCircle`: the space `X ×_χ U(1)`, with its points `TauCeti.OrbitCircle.mk`, which
  agree as described by `TauCeti.OrbitCircle.mk_eq_mk_iff`, the universal property
  `TauCeti.OrbitCircle.lift`, continuous by `TauCeti.OrbitCircle.continuous_lift`, and the
  projection `TauCeti.OrbitCircle.proj`.
* `TauCeti.OrbitCircle.Fiber`: its fibres over `X ⧸ G`, with points `TauCeti.OrbitCircle.fiberMk`.
* `TauCeti.OrbitCircle.fiberBundle`, `TauCeti.OrbitCircle.principalBundle`: for `χ` trivial on the
  stabilizers, the fibres form a principal circle bundle over `X ⧸ G`.

## References

* G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press, 1972, Chapter II.
* A. Adem, J. Leida and Y. Ruan, *Orbifolds and Stringy Topology*, Cambridge Tracts in Mathematics
  171, Cambridge University Press, 2007, Chapter 2 (orbifold bundles).
-/

public section

noncomputable section

open Bundle MulAction MulOpposite Set Topology

namespace TauCeti

variable {G : Type} [Group G] [TopologicalSpace G]

/-- The **circle of a character**: the unit circle, on which a topological group `G` acts through a
continuous character `χ : G →ₜ* U(1)`, by `g • w = χ(g) w`
(`TauCeti.CharacterCircle.toCircle_smul`).
-/
def CharacterCircle (_χ : G →ₜ* Circle) : Type := Circle

namespace CharacterCircle

variable (χ : G →ₜ* Circle)

instance instTopologicalSpace : TopologicalSpace (CharacterCircle χ) :=
  inferInstanceAs (TopologicalSpace Circle)

/-- The circle of `χ` as the unit circle. -/
def toCircle : CharacterCircle χ ≃ₜ Circle := Homeomorph.refl Circle

/-- `g ∈ G` acts on the circle of `χ` by multiplication by `χ g`. -/
instance instSMul : SMul G (CharacterCircle χ) where
  smul g w := (toCircle χ).symm (χ g * toCircle χ w)

variable {χ} in
/-- `g` acts on the circle of `χ` by multiplication by `χ g`. -/
@[simp]
theorem toCircle_smul (g : G) (w : CharacterCircle χ) :
    toCircle χ (g • w) = χ g * toCircle χ w :=
  (toCircle χ).apply_symm_apply _

/-- `G` acts on the circle of `χ` through `χ`. -/
instance instMulAction : MulAction G (CharacterCircle χ) where
  one_smul w := (toCircle χ).injective (by simp)
  mul_smul g h w := (toCircle χ).injective (by simp [mul_assoc])

instance instContinuousSMul : ContinuousSMul G (CharacterCircle χ) where
  continuous_smul := (toCircle χ).isInducing.continuous_iff.2 <| by
    simp only [Function.comp_def, toCircle_smul]
    exact (map_continuous χ).comp continuous_fst |>.mul <|
      (toCircle χ).continuous.comp continuous_snd

end CharacterCircle

/-! ### The circle bundle of a character over the orbit space -/

variable {X : Type} [MulAction G X]

variable (X) in
/-- The space `X ×_χ U(1)`: the quotient of `X × U(1)` by `(g • x, χ(g) w) ∼ (x, w)`. -/
abbrev OrbitCircle (χ : G →ₜ* Circle) : Type := BalancedProduct G X (CharacterCircle χ)

namespace OrbitCircle

variable {χ : G →ₜ* Circle}

variable (χ) in
/-- The point `[x, w]` of `X ×_χ U(1)`. -/
def mk (x : X) (w : Circle) : OrbitCircle X χ :=
  Quotient.mk _ (x, (CharacterCircle.toCircle χ).symm w)

/-- The point `[x, w]` is the class of `(x, w)` in the balanced product `X ×_G U(1)`. -/
theorem mk_def (x : X) (w : Circle) :
    mk χ x w = BalancedProduct.mk G x ((CharacterCircle.toCircle χ).symm w) :=
  (rfl)

/-- Two points `[x, w]` and `[y, v]` of `X ×_χ U(1)` agree exactly when
`(x, w) = (g • y, χ(g) v)` for some `g ∈ G`. -/
theorem mk_eq_mk_iff {x y : X} {w v : Circle} :
    mk χ x w = mk χ y v ↔ ∃ g : G, g • y = x ∧ χ g * v = w := by
  rw [mk_def, mk_def, BalancedProduct.mk_eq_mk_iff]
  refine exists_congr fun g ↦ and_congr_right' ?_
  rw [← (CharacterCircle.toCircle χ).injective.eq_iff, CharacterCircle.toCircle_smul,
    Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]

/-- The defining relation `[g • x, χ(g) w] = [x, w]`. -/
theorem mk_smul (g : G) (x : X) (w : Circle) : mk χ (g • x) (χ g * w) = mk χ x w := by
  have h : ((g • x, (CharacterCircle.toCircle χ).symm (χ g * w)) : X × CharacterCircle χ) =
      g • (x, (CharacterCircle.toCircle χ).symm w) :=
    Prod.ext rfl ((CharacterCircle.toCircle χ).injective (by simp))
  rw [mk, h]
  exact orbitRel.Quotient.quotient_smul_eq

/-- Moving the group element to the other factor, `[g • x, w] = [x, χ(g)⁻¹ w]`. -/
@[simp]
theorem mk_smul_left (g : G) (x : X) (w : Circle) : mk χ (g • x) w = mk χ x ((χ g)⁻¹ * w) := by
  rw [← mk_smul g x, mul_inv_cancel_left]

/-- A property of the points of `X ×_χ U(1)` may be checked on the points `[x, w]`. -/
@[elab_as_elim]
theorem ind {motive : OrbitCircle X χ → Prop} (h : ∀ x w, motive (mk χ x w)) (z) : motive z :=
  Quotient.ind (fun p ↦ h p.1 (CharacterCircle.toCircle χ p.2)) z

/-- A function `f` with `f (g • x) (χ(g) w) = f x w` descends to `X ×_χ U(1)`. -/
def lift {Y : Sort*} (f : X → Circle → Y) (hf : ∀ (g : G) x w, f (g • x) (χ g * w) = f x w) :
    OrbitCircle X χ → Y :=
  Quotient.lift (fun p ↦ f p.1 (CharacterCircle.toCircle χ p.2)) (by
    rintro _ p ⟨g, rfl⟩
    simpa only [Prod.smul_fst, Prod.smul_snd, CharacterCircle.toCircle_smul] using hf g _ _)

/-- `TauCeti.OrbitCircle.lift f` takes the value `f x w` at `[x, w]`. -/
@[simp]
theorem lift_mk {Y : Sort*} (f : X → Circle → Y)
    (hf : ∀ (g : G) x w, f (g • x) (χ g * w) = f x w) (x : X) (w : Circle) :
    lift f hf (mk χ x w) = f x w :=
  (rfl)

/-- The projection `[x, w] ↦ [x]` of `X ×_χ U(1)` to the orbit space of `X`. -/
abbrev proj : OrbitCircle X χ → orbitRel.Quotient G X :=
  BalancedProduct.proj (CharacterCircle χ) (q := Quotient.mk (orbitRel G X))
    fun _ _ ↦ orbitRel.Quotient.quotient_smul_eq

/-- The point `[x, w]` lies over the orbit of `x`. -/
@[simp]
theorem proj_mk (x : X) (w : Circle) : proj (mk χ x w) = Quotient.mk _ x :=
  BalancedProduct.proj_mk (CharacterCircle χ) _ x _

/-- The unit circle acts on `X ×_χ U(1)` from the right, by multiplication on the second factor. -/
instance instMulActionOp : MulAction Circleᵐᵒᵖ (OrbitCircle X χ) where
  smul c := lift (fun x w ↦ mk χ x (w * c.unop)) fun g x w ↦ by rw [mul_assoc, mk_smul]
  one_smul z := by
    induction z using ind with | h x w => exact congrArg (mk χ x) (mul_one w)
  mul_smul c d z := by
    induction z using ind with
    | h x w => exact congrArg (mk χ x) (mul_assoc w d.unop c.unop).symm

/-- The right action multiplies the second coordinate, `[x, w] · c = [x, w c]`. -/
@[simp]
theorem op_smul_mk (c : Circle) (x : X) (w : Circle) : op c • mk χ x w = mk χ x (w * c) :=
  (rfl)

/-- The right action of the circle preserves the fibres of the projection. -/
@[simp]
theorem proj_smul (c : Circleᵐᵒᵖ) (z : OrbitCircle X χ) : proj (c • z) = proj z :=
  z.ind fun _ _ ↦ by rw [← op_unop c, op_smul_mk, proj_mk, proj_mk]

variable (X χ) in
/-- The fibre of `X ×_χ U(1)` over an orbit of `X`. -/
abbrev Fiber (q : orbitRel.Quotient G X) : Type := MapFiber (proj : OrbitCircle X χ → _) q

/-- The right action of the unit circle on the fibres of `X ×_χ U(1)`. -/
instance instMulActionFiber (q : orbitRel.Quotient G X) : MulAction Circleᵐᵒᵖ (Fiber X χ q) :=
  MapFiber.mulAction proj_smul q

variable (χ) in
/-- The point `[x, w]` of `X ×_χ U(1)`, as a point of the fibre over the orbit of `x`. -/
def fiberMk (x : X) (w : Circle) : Fiber X χ (Quotient.mk _ x) := ⟨mk χ x w, proj_mk x w⟩

/-- The point of `X ×_χ U(1)` underlying `TauCeti.OrbitCircle.fiberMk`. -/
@[simp]
theorem coe_fiberMk (x : X) (w : Circle) : (fiberMk χ x w).val = mk χ x w :=
  (rfl)

/-- The right action multiplies the second coordinate, `[x, w] · c = [x, w c]`. -/
@[simp]
theorem op_smul_fiberMk (c : Circle) (x : X) (w : Circle) :
    op c • fiberMk χ x w = fiberMk χ x (w * c) :=
  Subtype.ext (by simp)

variable [TopologicalSpace X]

/-- The projection of `X × U(1)` to `X ×_χ U(1)` is an open quotient map. -/
theorem isOpenQuotientMap_mk [ContinuousConstSMul G X] :
    IsOpenQuotientMap fun p : X × Circle ↦ mk χ p.1 p.2 :=
  (MulAction.isOpenQuotientMap_quotientMk (T := X × CharacterCircle χ) (Γ := G)).comp
    ((Homeomorph.refl X).prodCongr (CharacterCircle.toCircle χ).symm).isOpenQuotientMap

/-- The function on `X ×_χ U(1)` induced by a jointly continuous function on `X × U(1)` is
continuous. -/
theorem continuous_lift [ContinuousConstSMul G X] {Y : Type*} [TopologicalSpace Y]
    {f : X → Circle → Y} (hf : ∀ (g : G) x w, f (g • x) (χ g * w) = f x w)
    (hfc : Continuous fun p : X × Circle ↦ f p.1 p.2) : Continuous (lift f hf) :=
  isOpenQuotientMap_mk.isQuotientMap.continuous_iff.2 hfc

/-- The point `[x, w]` of the total space of the circle bundle depends continuously on `x` and `w`,
and may be placed over any expression `f z` for the orbit of `x`. -/
theorem _root_.Continuous.totalSpaceMk_orbitCircle [ContinuousConstSMul G X] {Z : Type*}
    [TopologicalSpace Z] {f : Z → orbitRel.Quotient G X} {p : ∀ z, Fiber X χ (f z)} {a : Z → X}
    {w : Z → Circle} (ha : Continuous a) (hw : Continuous w)
    (hp : ∀ z, (p z).val = mk χ (a z) (w z)) :
    Continuous fun z ↦ TotalSpace.mk' Circle (f z) (p z) := by
  refine (MapFiber.totalSpaceHomeomorph Circle proj).isInducing.continuous_iff.2 ?_
  simp only [Function.comp_def, MapFiber.totalSpaceHomeomorph_apply, hp]
  exact isOpenQuotientMap_mk.continuous.comp (ha.prodMk hw)

/-! ### Charts from local phases -/

section Chart

variable [ContinuousConstSMul G X] {W : Set (orbitRel.Quotient G X)} (hW : IsOpen W)
  {u : X → Circle} (hu : ContinuousOn u (Quotient.mk (orbitRel G X) ⁻¹' W))
  (huχ : ∀ (g : G) (x : X), Quotient.mk (orbitRel G X) x ∈ W → u (g • x) = χ g * u x)

open Classical in
/-- The fibre coordinate `[x, w] ↦ u(x)⁻¹ w`, set to `1` outside the domain of `u`. -/
private def coord (huχ : ∀ (g : G) (x : X), Quotient.mk (orbitRel G X) x ∈ W →
    u (g • x) = χ g * u x) : OrbitCircle X χ → Circle :=
  lift (fun x w ↦ if Quotient.mk (orbitRel G X) x ∈ W then (u x)⁻¹ * w else 1) fun g x w ↦ by
    have : (Quotient.mk (orbitRel G X) (g • x)) = Quotient.mk (orbitRel G X) x :=
      orbitRel.Quotient.quotient_smul_eq
    by_cases hx : Quotient.mk (orbitRel G X) x ∈ W
    · simp only [this, hx, ite_true, huχ g x hx, mul_inv_rev]
      group
    · simp only [this, hx, ite_false]

omit [TopologicalSpace X] [ContinuousConstSMul G X] in
/-- The fibre coordinate of `[x, w]` over the domain of `u` is `u(x)⁻¹ w`. -/
private theorem coord_mk {x : X} (hx : Quotient.mk (orbitRel G X) x ∈ W) (w : Circle) :
    coord huχ (mk χ x w) = (u x)⁻¹ * w := by
  rw [coord, lift_mk, ite_eq_left hx]

omit [TopologicalSpace X] [ContinuousConstSMul G X] in
/-- The point `[x, u(x) v]` does not depend on the representative `x` of its orbit. -/
private theorem mk_out {x : X} (hx : Quotient.mk (orbitRel G X) x ∈ W) (v : Circle)
    (huχ : ∀ (g : G) (x : X), Quotient.mk (orbitRel G X) x ∈ W → u (g • x) = χ g * u x) :
    mk χ (Quotient.mk (orbitRel G X) x).out (u (Quotient.mk (orbitRel G X) x).out * v) =
      mk χ x (u x * v) := by
  obtain ⟨g, hg⟩ : ∃ g : G, g • x = (Quotient.mk (orbitRel G X) x).out :=
    orbitRel_apply.1 (Quotient.exact (Quotient.out_eq _))
  rw [← hg, huχ g x hx, mul_assoc, mk_smul]

/-- The trivialization of `X ×_χ U(1)` over an open set of orbits given by a map `u` to the circle
of weight `χ`: it sends `[x, w]` to `([x], u(x)⁻¹ w)`. -/
private def trivialization : Trivialization Circle (proj : OrbitCircle X χ → orbitRel.Quotient G X)
    where
  toFun z := (proj z, coord huχ z)
  invFun p := mk χ p.1.out (u p.1.out * p.2)
  source := proj ⁻¹' W
  target := W ×ˢ univ
  map_source' _ hz := ⟨hz, mem_univ _⟩
  map_target' := by
    rintro ⟨q, v⟩ ⟨hq, -⟩
    simpa only [mem_preimage, proj_mk, Quotient.out_eq] using hq
  left_inv' z hz := by
    induction z using ind with
    | h x w =>
      simp only [mem_preimage, proj_mk] at hz ⊢
      rw [coord_mk huχ hz, mk_out hz _ huχ, mul_inv_cancel_left]
  right_inv' := by
    rintro ⟨q, v⟩ ⟨hq, -⟩
    have hq' : Quotient.mk (orbitRel G X) q.out ∈ W := by rwa [Quotient.out_eq]
    simp only [proj_mk, Quotient.out_eq, coord_mk huχ hq', inv_mul_cancel_left]
  open_source := hW.preimage (BalancedProduct.continuous_proj _ _ continuous_quot_mk)
  open_target := hW.prod isOpen_univ
  continuousOn_toFun := by
    refine (BalancedProduct.continuous_proj _ _ continuous_quot_mk).continuousOn.prodMk ?_
    refine (isOpenQuotientMap_mk.isQuotientMap.continuousOn_isOpen_iff
      (hW.preimage (BalancedProduct.continuous_proj _ _ continuous_quot_mk))).2 ?_
    have hmem (p : X × Circle) (hp : p ∈ (fun p ↦ mk χ p.1 p.2) ⁻¹' (proj ⁻¹' W)) :
        Quotient.mk (orbitRel G X) p.1 ∈ W := by simpa only [mem_preimage, proj_mk] using hp
    exact ((hu.comp continuousOn_fst hmem).inv.mul continuousOn_snd).congr
      fun p hp ↦ coord_mk huχ (hmem p hp) p.2
  continuousOn_invFun := by
    have hq : IsOpenQuotientMap (Prod.map (Quotient.mk (orbitRel G X)) (id : Circle → Circle)) :=
      MulAction.isOpenQuotientMap_quotientMk.prodMap .id
    refine (hq.isQuotientMap.continuousOn_isOpen_iff (hW.prod isOpen_univ)).2 ?_
    exact (isOpenQuotientMap_mk.continuous.comp_continuousOn (continuousOn_fst.prodMk
      ((hu.comp continuousOn_fst fun _ hp ↦ (mem_prod.1 hp).1).mul continuousOn_snd))).congr
        fun p hp ↦ mk_out (mem_prod.1 hp).1 p.2 huχ
  baseSet := W
  open_baseSet := hW
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

/-- The second coordinate of the trivialization is the fibre coordinate. -/
@[simp]
private theorem trivialization_apply (z : OrbitCircle X χ) :
    (trivialization hW hu huχ z).2 = coord huχ z :=
  rfl

end Chart

/-! ### The principal circle bundle -/

variable [IsTopologicalGroup G] [CompactSpace G] [NormalSpace X] [T2Space X] [ContinuousSMul G X]

/-- Over a neighbourhood of every orbit on whose stabilizers `χ` is trivial, `X ×_χ U(1)` is
trivial, by a trivialization equivariant for the right action of `U(1)`. -/
private theorem exists_trivialization (hχ : ∀ x : X, ∀ s ∈ stabilizer G x, χ s = 1)
    (q : orbitRel.Quotient G X) :
    ∃ e : Trivialization Circle (proj : OrbitCircle X χ → orbitRel.Quotient G X),
      q ∈ e.baseSet ∧ ∀ z, proj z ∈ e.baseSet → ∀ c : Circle, (e (op c • z)).2 = (e z).2 * c := by
  induction q using Quotient.ind with | _ x₀
  -- A function of weight `χ` not vanishing at `x₀` has a phase of weight `χ` where it is nonzero.
  obtain ⟨F, hF, hFχ, hF₀⟩ := (exists_continuous_smul_eq_mul_ne_zero_iff
    (χ := (χ : G →* Circle)) (map_continuous χ) (x₀ := x₀)).2 (hχ x₀)
  obtain ⟨u, hu, -, huχ⟩ := exists_continuousOn_phase_smul_eq_mul hF hFχ
  let W : Set (orbitRel.Quotient G X) := Quotient.mk (orbitRel G X) '' {x | F x ≠ 0}
  have hmem (x : X) : Quotient.mk (orbitRel G X) x ∈ W ↔ F x ≠ 0 := by
    refine ⟨?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
    rintro ⟨y, hy, hyx⟩
    obtain ⟨g, rfl⟩ := orbitRel_apply.1 (Quotient.exact hyx)
    simpa [hFχ] using hy
  have hW : IsOpen W := MulAction.isOpenQuotientMap_quotientMk.isOpenMap _
    (isOpen_ne_fun hF continuous_const)
  have hpre : Quotient.mk (orbitRel G X) ⁻¹' W = {x | F x ≠ 0} := Set.ext hmem
  have huχ' (g : G) (x : X) (hx : Quotient.mk (orbitRel G X) x ∈ W) : u (g • x) = χ g * u x :=
    huχ g x ((hmem x).1 hx)
  refine ⟨trivialization hW (hpre ▸ hu) huχ', (hmem x₀).2 hF₀, fun z hz c ↦ ?_⟩
  induction z using ind with
  | h x w =>
    have hx : Quotient.mk (orbitRel G X) x ∈ W := by rwa [proj_mk] at hz
    rw [trivialization_apply, trivialization_apply, op_smul_mk, coord_mk huχ' hx, coord_mk huχ' hx,
      mul_assoc]

/-- The equivariant trivializations of `X ×_χ U(1)`, as an atlas. -/
private def atlas (hχ : ∀ x : X, ∀ s ∈ stabilizer G x, χ s = 1) :
    MapFiber.Atlas Circle (proj : OrbitCircle X χ → orbitRel.Quotient G X) :=
  .ofSet {e | ∀ z, proj z ∈ e.baseSet → ∀ c : Circle, (e (op c • z)).2 = (e z).2 * c} fun q ↦
    let ⟨e, hq, he⟩ := exists_trivialization hχ q
    ⟨e, he, hq⟩

/-- **The circle bundle of a character over an orbit space.** If `χ` is trivial on the stabilizers,
the fibres of `X ×_χ U(1) → X ⧸ G` form a circle bundle, whose total space is `X ×_χ U(1)` with its
quotient topology. -/
@[instance_reducible]
def fiberBundle (hχ : ∀ x : X, ∀ s ∈ stabilizer G x, χ s = 1) :
    FiberBundle Circle (Fiber X χ) :=
  (atlas hχ).fiberBundle

/-- If `χ` is trivial on the stabilizers, `X ×_χ U(1)` is a principal `U(1)`-bundle over `X ⧸ G`. -/
theorem principalBundle (hχ : ∀ x : X, ∀ s ∈ stabilizer G x, χ s = 1) :
    letI := fiberBundle hχ
    PrincipalBundle Circle (Fiber X χ) :=
  (atlas hχ).principalBundle proj_smul (by
    rw [atlas, MapFiber.Atlas.charts_ofSet]
    exact fun e he ↦ he)

end OrbitCircle
end TauCeti
