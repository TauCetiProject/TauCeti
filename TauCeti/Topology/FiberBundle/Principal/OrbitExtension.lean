/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Hom
public import Mathlib.Topology.Algebra.ConstMulAction
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Map
import TauCeti.Topology.Algebra.GroupAction.Quotient
public import TauCeti.Topology.Covering.BalancedProduct.Basic
public import TauCeti.Topology.FiberBundle.MapFiber
import TauCeti.Topology.FiberBundle.Principal.Projection

/-!
# Principal bundles over the orbit space of an action that need not be free

Let a group `G` act on a space `M` and let `ρ : G → T` be a homomorphism to a topological group.
The group `G` acts on `M × T` by `g • (x, t) = (g • x, ρ g * t)`, and `T` acts on the right on the
orbit space

`M ×_ρ T = (M × T) / G`,

which is `TauCeti.OrbitExtension ρ M`, the balanced product (`TauCeti.BalancedProduct`) of `M` with
`T`, on which `G` acts through `ρ`. When `M → M / G` is a principal `G`-bundle, `M ×_ρ T` is the
extension of its structure group along `ρ`. The point of this file is that `M ×_ρ T → M / G` can be
a principal `T`-bundle although `G` does not act freely on `M`. The condition is local triviality
of `ρ` along the action (`TauCeti.HasLocalEquivariantMaps`): every orbit has an invariant open
neighbourhood `V` with a continuous map `u : V → T` such that `u (g • x) = ρ g * u x`. This forces
`ρ` to be trivial on every stabilizer (`TauCeti.HasLocalEquivariantMaps.stabilizer_le_ker`); for a
continuous character of a compact group acting continuously on a normal Hausdorff space it is
equivalent to that.

Such a map `u` trivializes the projection over `V / G` by `[x, t] ↦ ([x], (u x)⁻¹ * t)`
(`TauCeti.OrbitExtension.trivialization`), so the orbit space of a locally free action carries
honest principal bundles, namely those of the homomorphisms with local equivariant maps. For
continuous characters of a compact group acting continuously on a normal Hausdorff space, these are
exactly the characters which are trivial on the stabilizers
(`TauCeti.hasLocalEquivariantMaps_iff_stabilizer_le_ker`).

## Main definitions

* `TauCeti.HasLocalEquivariantMaps ρ M`: `M` has local equivariant maps to `T`, on which `G` acts
  through `ρ`.
* `TauCeti.OrbitExtension ρ M`: the space `M ×_ρ T`, with its right action of `T`, its points
  `TauCeti.OrbitExtension.mk` and its projection `TauCeti.OrbitExtension.proj` onto `M / G`.
* `TauCeti.OrbitExtension.map`: the map `M ×_ρ T → M' ×_ρ' T'` induced by an equivariant map
  `M → M'` and a homomorphism `T → T'`.
* `TauCeti.OrbitExtension.fiberBundle`: the fibre bundle structure of `M ×_ρ T → M / G`.

## Main results

* `TauCeti.OrbitExtension.principalBundle`: if `M` has local equivariant maps to `T`, then
  `M ×_ρ T → M / G` is a principal `T`-bundle.
* `TauCeti.OrbitExtension.mem_trivializationAtlas_fiberBundle_iff`: its trivialization atlas
  consists of the trivializations given by continuous equivariant maps.

## References

* G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press, 1972, Chapter II,
  §§1–2 (twisted products and associated bundles).
* A. Adem, J. Leida and Y. Ruan, *Orbifolds and Stringy Topology*, Cambridge Tracts in Mathematics
  171, Cambridge University Press, 2007, Chapter 1 (bundles over quotient orbifolds).
-/

public section

noncomputable section

open Function MulAction MulOpposite Set Topology

namespace TauCeti

/-! ### Local equivariant maps -/

section LocalMaps

variable {G M T T' : Type*} [Group G] [MulAction G M] [TopologicalSpace M] [Group T]
  [TopologicalSpace T] [Group T'] [TopologicalSpace T']

variable (M) in
/-- The space `M` has **local equivariant maps** to `T`, on which `G` acts through `ρ : G → T`:
every orbit lies in an open set `W` of orbits over which there is a continuous map `u` to `T` with
`u (g • x) = ρ g * u x`. The values of `u` over other orbits are irrelevant. -/
def HasLocalEquivariantMaps (ρ : G →* T) : Prop :=
  ∀ q : orbitRel.Quotient G M, ∃ W : Set (orbitRel.Quotient G M), IsOpen W ∧ q ∈ W ∧
    ∃ u : M → T, ContinuousOn u (Quotient.mk (orbitRel G M) ⁻¹' W) ∧
      ∀ (g : G) (x : M), Quotient.mk (orbitRel G M) x ∈ W → u (g • x) = ρ g * u x

/-- The condition `TauCeti.HasLocalEquivariantMaps`, spelled out. Its data over an open set `W` of
orbits are what `TauCeti.OrbitExtension.trivialization` takes. -/
theorem hasLocalEquivariantMaps_iff {ρ : G →* T} :
    HasLocalEquivariantMaps M ρ ↔
      ∀ q : orbitRel.Quotient G M, ∃ W : Set (orbitRel.Quotient G M), IsOpen W ∧ q ∈ W ∧
        ∃ u : M → T, ContinuousOn u (Quotient.mk (orbitRel G M) ⁻¹' W) ∧
          ∀ (g : G) (x : M), Quotient.mk (orbitRel G M) x ∈ W → u (g • x) = ρ g * u x :=
  Iff.rfl

/-- Local equivariant maps exist when every point lies in an invariant open set with a continuous
equivariant map. -/
theorem HasLocalEquivariantMaps.of_forall_exists [ContinuousConstSMul G M] {ρ : G →* T}
    (h : ∀ x : M, ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ (∀ g : G, ∀ y ∈ V, g • y ∈ V) ∧
      ∃ u : M → T, ContinuousOn u V ∧ ∀ (g : G), ∀ y ∈ V, u (g • y) = ρ g * u y) :
    HasLocalEquivariantMaps M ρ := by
  intro q
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
  obtain ⟨V, hV, hxV, hVG, u, hu, huG⟩ := h x
  -- An invariant set is the preimage of its image in the orbit space.
  have hmem {y : M} (hy : Quotient.mk (orbitRel G M) y ∈ Quotient.mk (orbitRel G M) '' V) :
      y ∈ V := by
    obtain ⟨z, hz, hzy⟩ := hy
    obtain ⟨g, rfl⟩ := orbitRel_apply.1 (Quotient.exact hzy.symm)
    exact hVG g z hz
  exact ⟨_, isOpenQuotientMap_quotientMk.isOpenMap V hV, mem_image_of_mem _ hxV, u,
    hu.mono fun _ ↦ hmem, fun g y hy ↦ huG g y (hmem hy)⟩

/-- A homomorphism with local equivariant maps is trivial on every stabilizer. -/
theorem HasLocalEquivariantMaps.stabilizer_le_ker {ρ : G →* T} (h : HasLocalEquivariantMaps M ρ)
    (x : M) : stabilizer G x ≤ ρ.ker := by
  intro g hg
  obtain ⟨W, -, hW, u, -, hu⟩ := h (Quotient.mk _ x)
  have := hu g x hW
  rwa [mem_stabilizer_iff.1 hg, right_eq_mul] at this

/-- The trivial homomorphism has local equivariant maps: the constant ones. -/
theorem HasLocalEquivariantMaps.one : HasLocalEquivariantMaps M (1 : G →* T) := fun _ ↦
  ⟨univ, isOpen_univ, mem_univ _, 1, continuousOn_const, fun _ _ _ ↦ by simp⟩

/-- Local equivariant maps for `ρ` give ones for `χ ∘ ρ`. -/
theorem HasLocalEquivariantMaps.comp {ρ : G →* T} (h : HasLocalEquivariantMaps M ρ) {χ : T →* T'}
    (hχ : Continuous χ) : HasLocalEquivariantMaps M (χ.comp ρ) := fun q ↦
  let ⟨W, hW, hq, u, hu, huG⟩ := h q
  ⟨W, hW, hq, χ ∘ u, hχ.comp_continuousOn hu, fun g x hx ↦ by simp [huG g x hx]⟩

/-- Local equivariant maps for `ρ` and `ρ'` give ones for `(ρ, ρ') : G → T × T'`. -/
theorem HasLocalEquivariantMaps.prod {ρ : G →* T} {ρ' : G →* T'}
    (h : HasLocalEquivariantMaps M ρ) (h' : HasLocalEquivariantMaps M ρ') :
    HasLocalEquivariantMaps M (ρ.prod ρ') := fun q ↦
  let ⟨W, hW, hq, u, hu, huG⟩ := h q
  let ⟨W', hW', hq', u', hu', huG'⟩ := h' q
  ⟨W ∩ W', hW.inter hW', ⟨hq, hq'⟩, fun x ↦ (u x, u' x),
    (hu.mono (preimage_mono inter_subset_left)).prodMk
      (hu'.mono (preimage_mono inter_subset_right)),
    fun g x hx ↦ Prod.ext (huG g x hx.1) (huG' g x hx.2)⟩

/-- **Local equivariant maps pull back.** Let `φ : M → M'` be continuous and equivariant along
`σ : G → G'`, and let `ρ' (σ g) = ρ g`. Local equivariant maps for `ρ'` on `M'` give ones for `ρ`
on `M`, by composition with `φ`. -/
theorem HasLocalEquivariantMaps.comap {G' M' : Type*} [Group G'] [MulAction G' M']
    [TopologicalSpace M'] {ρ : G →* T} {ρ' : G' →* T} {σ : G → G'}
    (h : HasLocalEquivariantMaps M' ρ') (φ : M →ₑ[σ] M') (hφ : Continuous φ)
    (hσ : ∀ g, ρ' (σ g) = ρ g) : HasLocalEquivariantMaps M ρ := fun q ↦
  let ⟨W, hW, hq, u, hu, huG⟩ := h (φ.orbitRelQuotientMap q)
  have hmk (x : M) : φ.orbitRelQuotientMap (Quotient.mk _ x) ∈ W → Quotient.mk _ (φ x) ∈ W :=
    fun hx ↦ φ.orbitRelQuotientMap_mk x ▸ hx
  ⟨φ.orbitRelQuotientMap ⁻¹' W, hW.preimage (φ.continuous_orbitRelQuotientMap hφ), hq, u ∘ φ,
    hu.comp hφ.continuousOn hmk, fun g x hx ↦ by
      rw [comp_apply, map_smulₛₗ, huG _ _ (hmk x hx), hσ, comp_apply]⟩

section Algebra

variable {A : Type*} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] {χ ψ : G →* A}

/-- Local equivariant maps for `χ` and `ψ` give ones for `χ * ψ`. -/
theorem HasLocalEquivariantMaps.mul (h : HasLocalEquivariantMaps M χ)
    (h' : HasLocalEquivariantMaps M ψ) : HasLocalEquivariantMaps M (χ * ψ) :=
  (h.prod h').comp (χ := MonoidHom.fst A A * MonoidHom.snd A A) continuous_mul

/-- Local equivariant maps for `χ` give ones for its powers. -/
theorem HasLocalEquivariantMaps.pow (h : HasLocalEquivariantMaps M χ) (k : ℕ) :
    HasLocalEquivariantMaps M (χ ^ k) :=
  h.comp (χ := powMonoidHom k) (continuous_pow k)

/-- Local equivariant maps for `χ` give ones for its inverse. -/
theorem HasLocalEquivariantMaps.inv (h : HasLocalEquivariantMaps M χ) :
    HasLocalEquivariantMaps M χ⁻¹ :=
  h.comp (χ := invMonoidHom) continuous_inv

end Algebra

end LocalMaps

/-! ### The space `M ×_ρ T` -/

section Space

universe u v

variable {G : Type*} {T : Type v} [Group G] [Group T] (ρ : G →* T) (M : Type u)

/-- The group `T` with the left action of `G` through `ρ`, `g • t = ρ g * t`. -/
private def LeftThrough (_ : G →* T) : Type v := T

private instance [TopologicalSpace T] : TopologicalSpace (LeftThrough ρ) :=
  inferInstanceAs (TopologicalSpace T)

private instance : MulAction G (LeftThrough ρ) := MulAction.compHom T ρ

/-- The action of `G` on `LeftThrough ρ`, read in `T`. Proofs that need this unfolding of
`MulAction.compHom` go through this lemma. -/
private theorem leftThrough_smul_def (g : G) (t : LeftThrough ρ) :
    g • t = HMul.hMul (α := T) (β := T) (γ := T) (ρ g) t :=
  rfl

private instance [TopologicalSpace T] [ContinuousConstSMul T T] :
    ContinuousConstSMul G (LeftThrough ρ) :=
  ⟨fun g ↦ (continuous_const_smul (T := T) (ρ g)).congr fun t ↦ (leftThrough_smul_def ρ g t).symm⟩

variable [MulAction G M]

/-- **The extension of an action along a homomorphism.** For a homomorphism `ρ : G → T` and an
action of `G` on `M`, the space `M ×_ρ T` of orbits of `G` on `M × T` for the action
`g • (x, t) = (g • x, ρ g * t)`. It lies over the orbit space `M / G`, and `T` acts on it on the
right. -/
def OrbitExtension : Type (max u v) := BalancedProduct G M (LeftThrough ρ)

namespace OrbitExtension

@[no_expose]
instance [TopologicalSpace M] [TopologicalSpace T] : TopologicalSpace (OrbitExtension ρ M) :=
  inferInstanceAs (TopologicalSpace (BalancedProduct G M (LeftThrough ρ)))

/-- Right multiplication by `s` on the second coordinate, `[x, t] ↦ [x, t * s]`. -/
private def mulRight (s : T) :
    BalancedProduct G M (LeftThrough ρ) → BalancedProduct G M (LeftThrough ρ) :=
  BalancedProduct.mapRight (fun t : T ↦ (t * s : T)) fun g t ↦
    (congrArg (fun r : T ↦ r * s) (leftThrough_smul_def ρ g t)).trans <|
      (mul_assoc (G := T) (ρ g) t s).trans (leftThrough_smul_def ρ g _).symm

private theorem mulRight_mk (s : T) (x : M) (t : T) :
    mulRight ρ M s (BalancedProduct.mk G (A := LeftThrough ρ) x t) =
      BalancedProduct.mk G (A := LeftThrough ρ) x (t * s : T) :=
  BalancedProduct.mapRight_mk _ _ _ _

/-- The right action `[x, t] · s = [x, t * s]` of `T` on `M ×_ρ T`. -/
@[no_expose]
instance : MulAction Tᵐᵒᵖ (OrbitExtension ρ M) where
  smul s := mulRight ρ M s.unop
  one_smul p := BalancedProduct.ind (fun x t ↦ (mulRight_mk ρ M 1 x t).trans
    (congrArg (BalancedProduct.mk G (A := LeftThrough ρ) x) (mul_one (M := T) t))) p
  mul_smul s s' p := BalancedProduct.ind (fun x t ↦ (mulRight_mk ρ M _ x t).trans <|
    (congrArg (BalancedProduct.mk G (A := LeftThrough ρ) x)
      (mul_assoc (G := T) t s'.unop s.unop).symm).trans <|
        ((congrArg (mulRight ρ M s.unop) (mulRight_mk ρ M s'.unop x t)).trans
          (mulRight_mk ρ M s.unop x _)).symm) p

variable {M}

/-- The point `[x, t]` of `M ×_ρ T`. -/
def mk (x : M) (t : T) : OrbitExtension ρ M :=
  BalancedProduct.mk G (A := LeftThrough ρ) x t

variable {ρ}

/-- Every point of `M ×_ρ T` is of the form `[x, t]`. -/
@[elab_as_elim, induction_eliminator]
theorem ind {motive : OrbitExtension ρ M → Prop} (mk : ∀ x t, motive (mk ρ x t))
    (p : OrbitExtension ρ M) : motive p :=
  BalancedProduct.ind mk p

/-- Every point of `M ×_ρ T` has a representative. -/
theorem exists_mk_eq (p : OrbitExtension ρ M) : ∃ q : M × T, mk ρ q.1 q.2 = p := by
  induction p with | mk x t => exact ⟨(x, t), rfl⟩

/-- Two pairs give the same point of `M ×_ρ T` exactly when an element of `G` carries one to the
other. -/
theorem mk_eq_mk_iff {x y : M} {t s : T} :
    mk ρ x t = mk ρ y s ↔ ∃ g : G, g • y = x ∧ ρ g * s = t :=
  (BalancedProduct.mk_eq_mk_iff (A := LeftThrough ρ)).trans <| exists_congr fun g ↦
    and_congr_right' (Eq.congr_left (leftThrough_smul_def ρ g s))

/-- The defining relation `[g • x, ρ g * t] = [x, t]` of `M ×_ρ T`. -/
@[simp]
theorem mk_smul (g : G) (x : M) (t : T) : mk ρ (g • x) (ρ g * t) = mk ρ x t :=
  mk_eq_mk_iff.2 ⟨g, rfl, rfl⟩

/-- Moving `g` across: `[g • x, t] = [x, (ρ g)⁻¹ * t]`. -/
theorem mk_smul_left (g : G) (x : M) (t : T) : mk ρ (g • x) t = mk ρ x ((ρ g)⁻¹ * t) := by
  rw [← mk_smul g x, mul_inv_cancel_left]

@[simp]
theorem op_smul_mk (s : T) (x : M) (t : T) : op s • mk ρ x t = mk ρ x (t * s) :=
  mulRight_mk ρ M s x t

variable (ρ M) in
/-- The projection `[x, t] ↦ [x]` of `M ×_ρ T` onto the orbit space `M / G`. -/
def proj : OrbitExtension ρ M → orbitRel.Quotient G M :=
  BalancedProduct.proj (LeftThrough ρ) (q := Quotient.mk (orbitRel G M)) fun g _ ↦
    Quotient.sound ⟨g, rfl⟩

@[simp]
theorem proj_mk (x : M) (t : T) : proj ρ M (mk ρ x t) = Quotient.mk (orbitRel G M) x :=
  BalancedProduct.proj_mk (A := LeftThrough ρ) _ x t

/-- The right action of `T` preserves the fibres of the projection onto `M / G`. -/
@[simp]
theorem proj_smul (s : Tᵐᵒᵖ) (p : OrbitExtension ρ M) : proj ρ M (s • p) = proj ρ M p := by
  induction p with | mk x t => rw [← op_unop s, op_smul_mk, proj_mk, proj_mk]

/-- The fibres of the projection onto `M / G` are the orbits of the right action of `T`. -/
theorem proj_eq_proj_iff (p q : OrbitExtension ρ M) :
    proj ρ M p = proj ρ M q ↔ ∃ t : T, op t • p = q := by
  refine ⟨fun h ↦ ?_, fun ⟨t, ht⟩ ↦ ht ▸ (proj_smul (op t) p).symm⟩
  induction p with | mk x t =>
  induction q with | mk y s =>
  rw [proj_mk, proj_mk] at h
  obtain ⟨g, rfl⟩ := orbitRel_apply.1 (Quotient.exact h)
  exact ⟨t⁻¹ * (ρ g * s), by rw [op_smul_mk, mul_inv_cancel_left, mk_smul]⟩

variable [TopologicalSpace M] [TopologicalSpace T]

/-- The map `(x, t) ↦ [x, t]` is an open quotient map. -/
theorem isOpenQuotientMap_mk [ContinuousConstSMul G M] [ContinuousConstSMul T T] :
    IsOpenQuotientMap fun p : M × T ↦ mk ρ p.1 p.2 :=
  isOpenQuotientMap_quotientMk (Γ := G) (T := M × LeftThrough ρ)

/-- The map `(x, t) ↦ [x, t]` is continuous. -/
theorem continuous_mk : Continuous fun p : M × T ↦ mk ρ p.1 p.2 :=
  BalancedProduct.continuous_mk (A := LeftThrough ρ)

/-- The right action of `T` on `M ×_ρ T` is continuous. -/
instance [ContinuousMul T] [ContinuousConstSMul G M] :
    ContinuousSMul Tᵐᵒᵖ (OrbitExtension ρ M) where
  continuous_smul := by
    rw [(IsOpenQuotientMap.id.prodMap isOpenQuotientMap_mk).isQuotientMap.continuous_iff]
    exact (continuous_mk.comp (continuous_snd.fst.prodMk
      (continuous_snd.snd.mul (continuous_unop.comp continuous_fst)))).congr
        fun p ↦ (op_smul_mk p.1.unop p.2.1 p.2.2).symm

/-- The projection of `M ×_ρ T` onto the orbit space `M / G` is continuous. -/
@[continuity, fun_prop]
theorem continuous_proj : Continuous (proj ρ M) :=
  BalancedProduct.continuous_proj _ _ continuous_quotient_mk'

/-! ### Induced maps -/

section Map

variable {G' T' M' : Type*} [Group G'] [Group T'] [MulAction G' M'] {ρ' : G' →* T'} {σ : G → G'}

omit [TopologicalSpace M] [TopologicalSpace T] in
/-- The map `M ×_ρ T → M' ×_ρ' T'`, `[x, t] ↦ [f x, χ t]`, induced by a map `f : M → M'`
equivariant along `σ : G → G'` and a homomorphism `χ : T → T'` with `χ ∘ ρ = ρ' ∘ σ`. -/
def map (f : M →ₑ[σ] M') (χ : T →* T') (h : ∀ g, χ (ρ g) = ρ' (σ g)) :
    OrbitExtension ρ M → OrbitExtension ρ' M' :=
  Quotient.lift (fun p ↦ mk ρ' (f p.1) (χ p.2)) fun p q hpq ↦ by
    obtain ⟨g, rfl⟩ := orbitRel_apply.1 hpq
    refine mk_eq_mk_iff.2 ⟨σ g, (map_smulₛₗ f g q.1).symm, ?_⟩
    exact ((congrArg (· * χ q.2) (h g).symm).trans (map_mul χ (ρ g) q.2).symm).trans
      (congrArg χ (leftThrough_smul_def ρ g q.2).symm)

variable (f : M →ₑ[σ] M') (χ : T →* T') (h : ∀ g, χ (ρ g) = ρ' (σ g))

omit [TopologicalSpace M] [TopologicalSpace T] in
@[simp]
theorem map_mk (x : M) (t : T) : map f χ h (mk ρ x t) = mk ρ' (f x) (χ t) :=
  (rfl)

omit [TopologicalSpace M] [TopologicalSpace T] in
/-- The induced map is equivariant along `χ` for the right actions. -/
@[simp]
theorem map_op_smul (s : T) (p : OrbitExtension ρ M) :
    map f χ h (op s • p) = op (χ s) • map f χ h p := by
  induction p with | mk x t => simp

omit [TopologicalSpace M] [TopologicalSpace T] in
/-- The induced map covers the map of orbit spaces induced by `f`. -/
@[simp]
theorem proj_map (p : OrbitExtension ρ M) :
    proj ρ' M' (map f χ h p) = f.orbitRelQuotientMap (proj ρ M p) := by
  induction p with | mk x t => simp

omit [TopologicalSpace M] [TopologicalSpace T] in
/-- The identity maps induce the identity. -/
@[simp]
theorem map_id : map (ρ := ρ) (MulActionHom.id G) (MonoidHom.id T) (fun _ ↦ rfl) =
    (id : OrbitExtension ρ M → OrbitExtension ρ M) := by
  funext p
  induction p with | mk x t => simp

omit [TopologicalSpace M] [TopologicalSpace T] in
/-- Induced maps compose: the map induced by `f` and `χ`, followed by the one induced by `f'` and
`χ'`, is the map induced by `f' ∘ f` and `χ' ∘ χ`. -/
theorem map_map {G'' T'' M'' : Type*} [Group G''] [Group T''] [MulAction G'' M'']
    {ρ'' : G'' →* T''} {σ' : G' → G''} {σ'' : G → G''} [CompTriple σ σ' σ''] (f' : M' →ₑ[σ'] M'')
    (χ' : T' →* T'') (h' : ∀ g, χ' (ρ' g) = ρ'' (σ' g)) (p : OrbitExtension ρ M) :
    map f' χ' h' (map f χ h p) = map (f'.comp f) (χ'.comp χ) (fun g ↦ by
      rw [MonoidHom.comp_apply, h, h',
        CompTriple.comp_apply (φ := σ) (ψ := σ') (χ := σ'') inferInstance]) p := by
  induction p with | mk x t => simp

/-- The map induced by continuous maps is continuous. -/
theorem continuous_map [TopologicalSpace M'] [TopologicalSpace T'] (hf : Continuous f)
    (hχ : Continuous χ) : Continuous (map f χ h) :=
  Continuous.quotient_lift (continuous_mk.comp
    ((hf.comp continuous_fst).prodMk (hχ.comp continuous_snd))) _

end Map

/-! ### Trivializations -/

variable [IsTopologicalGroup T] [ContinuousConstSMul G M] {W : Set (orbitRel.Quotient G M)}
  {u : M → T}

variable (ρ) in
/-- The local section `[x] ↦ [x, u x]` of the projection given by a map `u`, read on a
representative. -/
private def localSection (u : M → T) (q : orbitRel.Quotient G M) : OrbitExtension ρ M :=
  mk ρ q.out (u q.out)

omit [TopologicalSpace M] [TopologicalSpace T] [IsTopologicalGroup T] [ContinuousConstSMul G M] in
private theorem proj_localSection (q : orbitRel.Quotient G M) : proj ρ M (localSection ρ u q) = q :=
  (proj_mk _ _).trans q.out_eq

omit [TopologicalSpace M] [TopologicalSpace T] [IsTopologicalGroup T] [ContinuousConstSMul G M] in
private theorem localSection_mk
    (hu : ∀ (g : G) (x : M), Quotient.mk (orbitRel G M) x ∈ W → u (g • x) = ρ g * u x) {x : M}
    (hx : Quotient.mk (orbitRel G M) x ∈ W) :
    localSection ρ u (Quotient.mk (orbitRel G M) x) = mk ρ x (u x) := by
  obtain ⟨g, hg⟩ := orbitRel_apply.1 (Quotient.mk_out (s := orbitRel G M) x)
  rw [localSection, ← hg]
  simp only [hu g x hx, mk_smul]

omit [TopologicalSpace M] [TopologicalSpace T] [IsTopologicalGroup T] [ContinuousConstSMul G M] in
/-- The right action of `T` is free along the local section given by an equivariant map. -/
private theorem eq_one_of_op_smul_localSection_eq
    (hu : ∀ (g : G) (x : M), Quotient.mk (orbitRel G M) x ∈ W → u (g • x) = ρ g * u x)
    (q : orbitRel.Quotient G M) (hq : q ∈ W) (s : T)
    (hs : op s • localSection ρ u q = localSection ρ u q) : s = 1 := by
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
  rw [localSection_mk hu hq, op_smul_mk, mk_eq_mk_iff] at hs
  obtain ⟨g, hgx, hg⟩ := hs
  rwa [← hu g x hq, hgx, left_eq_mul] at hg

omit [TopologicalSpace M] [TopologicalSpace T] [IsTopologicalGroup T] [ContinuousConstSMul G M] in
private theorem sectionCoord_mk
    (hu : ∀ (g : G) (x : M), Quotient.mk (orbitRel G M) x ∈ W → u (g • x) = ρ g * u x) {x : M}
    (hx : Quotient.mk (orbitRel G M) x ∈ W) (t : T) :
    PrincipalBundle.sectionCoord (U := W) proj_eq_proj_iff
      (fun q _ ↦ proj_localSection (u := u) q) (mk ρ x t) = (u x)⁻¹ * t := by
  have := PrincipalBundle.sectionCoord_op_smul_section proj_eq_proj_iff
    (eq_one_of_op_smul_localSection_eq hu) (fun q _ ↦ proj_localSection q) hx ((u x)⁻¹ * t)
  rwa [localSection_mk hu hx, op_smul_mk, mul_inv_cancel_left] at this

/-- **The trivialization given by an equivariant map.** Let `W` be an open set of orbits and `u` a
map to `T`, continuous and with `u (g • x) = ρ g * u x` over `W`. Then `[x, t] ↦ ([x], (u x)⁻¹ * t)`
trivializes `M ×_ρ T → M / G` over `W`, with inverse `([x], t) ↦ [x, u x * t]`. It is the
trivialization given by the local section `[x] ↦ [x, u x]`. -/
def trivialization (hW : IsOpen W) (hu : ContinuousOn u (Quotient.mk (orbitRel G M) ⁻¹' W))
    (hu_smul : ∀ (g : G) (x : M), Quotient.mk (orbitRel G M) x ∈ W → u (g • x) = ρ g * u x) :
    Bundle.Trivialization T (proj ρ M) :=
  continuous_proj.actionTrivializationOfSection proj_eq_proj_iff hW
    (eq_one_of_op_smul_localSection_eq hu_smul) (fun q _ ↦ proj_localSection q)
    (by
      rw [isOpenQuotientMap_mk.isQuotientMap.continuousOn_isOpen_iff (hW.preimage continuous_proj)]
      have hW (p : M × T) (hp : p ∈ (fun p : M × T ↦ mk ρ p.1 p.2) ⁻¹' (proj ρ M ⁻¹' W)) :
          Quotient.mk (orbitRel G M) p.1 ∈ W := proj_mk (ρ := ρ) p.1 p.2 ▸ hp
      exact ((hu.comp continuousOn_fst hW).inv.mul continuousOn_snd).congr
        fun p hp ↦ sectionCoord_mk hu_smul (hW p hp) p.2)
    (by
      have hq : IsOpenQuotientMap (Prod.map (Quotient.mk (orbitRel G M)) (id : T → T)) :=
        isOpenQuotientMap_quotientMk.prodMap .id
      rw [hq.isQuotientMap.continuousOn_isOpen_iff (hW.prod isOpen_univ)]
      refine (continuous_mk.comp_continuousOn (continuousOn_fst.prodMk
        ((hu.comp continuousOn_fst fun _ ↦ And.left).mul continuousOn_snd))).congr fun p hp ↦ ?_
      exact (congrArg (op p.2 • ·) (localSection_mk hu_smul hp.1)).trans (op_smul_mk _ _ _))

section Trivialization

variable (hW : IsOpen W) (hu : ContinuousOn u (Quotient.mk (orbitRel G M) ⁻¹' W))
  (hu_smul : ∀ (g : G) (x : M), Quotient.mk (orbitRel G M) x ∈ W → u (g • x) = ρ g * u x)

@[simp]
theorem trivialization_baseSet : (trivialization hW hu hu_smul).baseSet = W :=
  continuous_proj.baseSet_actionTrivializationOfSection ..

/-- Over `W`, the trivialization given by `u` sends `[x, t]` to `([x], (u x)⁻¹ * t)`. -/
theorem trivialization_mk {x : M} (hx : Quotient.mk (orbitRel G M) x ∈ W) (t : T) :
    trivialization hW hu hu_smul (mk ρ x t) = (Quotient.mk (orbitRel G M) x, (u x)⁻¹ * t) :=
  (continuous_proj.actionTrivializationOfSection_apply ..).trans <|
    Prod.ext (proj_mk x t) (sectionCoord_mk hu_smul hx t)

/-- Over `W`, the inverse of the trivialization given by `u` sends `([x], t)` to `[x, u x * t]`. -/
theorem trivialization_symm_apply {x : M} (hx : Quotient.mk (orbitRel G M) x ∈ W) (t : T) :
    (trivialization hW hu hu_smul).toOpenPartialHomeomorph.symm (Quotient.mk (orbitRel G M) x, t) =
      mk ρ x (u x * t) :=
  (continuous_proj.actionTrivializationOfSection_symm_apply _ _ _ _ _ _ hx).trans <|
    (congrArg (op t • ·) (localSection_mk hu_smul hx)).trans (op_smul_mk _ _ _)

/-- Over `W`, the trivialization given by `u` turns the right action of `T` into right
multiplication. -/
theorem trivialization_op_smul_snd {p : OrbitExtension ρ M} (hp : proj ρ M p ∈ W) (s : T) :
    (trivialization hW hu hu_smul (op s • p)).2 = (trivialization hW hu hu_smul p).2 * s := by
  simp only [trivialization, Continuous.actionTrivializationOfSection_apply]
  exact PrincipalBundle.sectionCoord_op_smul proj_eq_proj_iff
    (eq_one_of_op_smul_localSection_eq hu_smul) _ hp s

end Trivialization

/-! ### The principal bundle -/

variable (ρ M) in
omit [TopologicalSpace M] [TopologicalSpace T] [IsTopologicalGroup T] [ContinuousConstSMul G M] in
/-- The fibre of `M ×_ρ T` over an orbit. -/
abbrev Fiber (q : orbitRel.Quotient G M) : Type _ := MapFiber (proj ρ M) q

omit [TopologicalSpace M] [TopologicalSpace T] [IsTopologicalGroup T] [ContinuousConstSMul G M] in
/-- The right action of `T` on the fibres of `M ×_ρ T`. -/
instance (q : orbitRel.Quotient G M) : MulAction Tᵐᵒᵖ (Fiber ρ M q) :=
  MapFiber.mulAction proj_smul q

variable (h : HasLocalEquivariantMaps M ρ)

/-- The atlas of `M ×_ρ T → M / G` consisting of the trivializations given by all local equivariant
maps. -/
private def atlas : MapFiber.Atlas T (proj ρ M) :=
  .ofSet {e | ∃ (W : Set (orbitRel.Quotient G M)) (u : M → T) (hW : IsOpen W)
      (hu : ContinuousOn u (Quotient.mk (orbitRel G M) ⁻¹' W))
      (hu_smul : ∀ (g : G) (x : M), Quotient.mk (orbitRel G M) x ∈ W → u (g • x) = ρ g * u x),
      trivialization hW hu hu_smul = e} fun q ↦
    let ⟨W, hW, hq, u, hu, hu_smul⟩ := h q
    ⟨_, ⟨W, u, hW, hu, hu_smul, rfl⟩, (trivialization_baseSet hW hu hu_smul).symm ▸ hq⟩

/-- **The fibre bundle `M ×_ρ T → M / G`**, when `M` has local equivariant maps to `T`. Its total
space is `OrbitExtension ρ M` with its quotient topology. -/
@[instance_reducible]
def fiberBundle : FiberBundle T (Fiber ρ M) := (atlas h).fiberBundle

/-- The trivialization atlas of `M ×_ρ T → M / G` consists of the trivializations given by all
continuous equivariant maps over open sets of orbits. -/
theorem mem_trivializationAtlas_fiberBundle_iff
    (e : Bundle.Trivialization T (Bundle.TotalSpace.proj (F := T) (E := Fiber ρ M))) :
    letI := fiberBundle h
    e ∈ trivializationAtlas T (Fiber ρ M) ↔
      ∃ (W : Set (orbitRel.Quotient G M)) (u : M → T) (hW : IsOpen W)
        (hu : ContinuousOn u (Quotient.mk (orbitRel G M) ⁻¹' W))
        (hu_smul : ∀ (g : G) (x : M), Quotient.mk (orbitRel G M) x ∈ W → u (g • x) = ρ g * u x),
        (trivialization hW hu hu_smul).toMapFiber = e := by
  refine ((atlas h).mem_trivializationAtlas_iff e).trans ?_
  rw [atlas, MapFiber.Atlas.charts_ofSet]
  constructor
  · rintro ⟨_, ⟨W, u, hW, hu, hu_smul, rfl⟩, rfl⟩
    exact ⟨W, u, hW, hu, hu_smul, rfl⟩
  · rintro ⟨W, u, hW, hu, hu_smul, rfl⟩
    exact ⟨_, ⟨W, u, hW, hu, hu_smul, rfl⟩, rfl⟩

/-- **Principal bundles over orbit spaces of actions that need not be free.** Let `G` act on `M` by
homeomorphisms, and let `ρ : G → T` be a homomorphism to a topological group for which `M` has local
equivariant maps to `T`. Then `M ×_ρ T → M / G` is a principal `T`-bundle. -/
theorem principalBundle :
    letI := fiberBundle h
    PrincipalBundle T (Fiber ρ M) :=
  (atlas h).principalBundle proj_smul <| by
    rw [atlas, MapFiber.Atlas.charts_ofSet]
    rintro _ ⟨W, u, hW, hu, hu_smul, rfl⟩ p hp s
    exact trivialization_op_smul_snd hW hu hu_smul (trivialization_baseSet hW hu hu_smul ▸ hp) s

end OrbitExtension

end Space

end TauCeti
