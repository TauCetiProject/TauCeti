/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupHomology.Relative.BarH1
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Relative.LeftQuotient

/-!
# The relative bar complex of a subgroup and the presentation of `H₁(G, H; M)`

For a subgroup `H ≤ G` and a representation `M` of `G`, the relative left-action bar complex is
`C_*(G, H; M) = C_*(G; M) / C_*(H; M)`. It vanishes in degree zero, so its first homology is the
quotient of the `1`-chains `[g] ⊗ m` of `G` by the chains of `H` and by the boundaries
`[g] ⊗ g' • m - [g g'] ⊗ m + [g'] ⊗ m`. This is the module `TauCeti.RelativeBarH1 H M`, through
which the universal extension of `M` with trivial kernel and a section over `H` is described. This
file proves that identification, and with it that `RelativeBarH1 H M` is the relative group homology
`H₁(G, H; M)` defined from Mathlib's inhomogeneous chains.

## Main definitions

* `TauCeti.relativeBarChains H M`: the relative left-action bar complex.
* `TauCeti.relativeBarChains.mk H M g m`: the class of `[g] ⊗ m` in its first homology.
* `TauCeti.relativeBarChains.homologyOneIso`: the isomorphism of its first homology with
  `RelativeBarH1 H M`, matching the classes `[g] ⊗ m`.
* `TauCeti.relativeBarChains.map`: the chain map induced by a map of pairs and a coefficient map.
* `TauCeti.relativeBarH1Iso`: the isomorphism of `RelativeBarH1 H M` with the relative group
  homology `H₁(G, H; M)`.

## Main results

* `TauCeti.relativeBarChains.isZero_X_zero`, `TauCeti.relativeBarChains.isZero_X_top`: the relative
  chains vanish in degree zero, and in every degree if `H = G`.
* `TauCeti.relativeBarChains.homologyMap_comp_homologyOneIso_hom`: `homologyOneIso` is natural; a
  map of pairs `f` and a coefficient map `u` send `[g] ⊗ m` to `[f g] ⊗ u m`.
* `TauCeti.relativeBarChains.leftQuotientδ_mk`, `TauCeti.δ_relativeBarH1Iso_hom_mk`: the connecting
  map to `H₀(H; M)` sends `[g] ⊗ m` to the class of `g • m - m`, up to the sign of the mapping cone.

## References

* T. Feng, S. Galatius, A. Venkatesh, *The Galois action on symplectic K-theory*, Invent. Math.
  (2023), §7.1, equations (7.5)–(7.8).
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex Finsupp TauCeti.groupHomology

universe u

namespace TauCeti

open relativeGroupHomology

variable {k G : Type u} [CommRing k] [Group G] (H : Subgroup G) (M : Rep.{u} k G)

/-- The relative left-action bar complex `C_*(G, H; M) = C_*(G; M) / C_*(H; M)` of a subgroup
`H ≤ G` and a representation `M` of `G`. -/
abbrev relativeBarChains : ChainComplex (ModuleCat k) ℕ :=
  leftQuotientChains H.subtype (𝟙 (Rep.res H.subtype M))

namespace relativeBarChains

/-- The relative chains vanish in degree zero. -/
lemma isZero_X_zero : IsZero ((relativeBarChains H M).X 0) :=
  isZero_leftQuotientChains_X_zero _ _ fun x ↦ ⟨x, rfl⟩

/-- For `H = G` the relative chains vanish in every degree. -/
lemma isZero_X_top (n : ℕ) : IsZero ((relativeBarChains (⊤ : Subgroup G) M).X n) :=
  isZero_leftQuotientChains_X_of_surjective _ _ (fun g ↦ ⟨⟨g, Subgroup.mem_top g⟩, rfl⟩)
    (fun x ↦ ⟨x, rfl⟩) n

/-- Every relative `1`-chain is a cycle. -/
lemma d_one_zero : (relativeBarChains H M).d 1 0 = 0 :=
  (isZero_X_zero H M).eq_of_tgt _ _

/-- The map from the `1`-chains of `G` to `H₁(G, H; M)`: every `1`-chain is a relative cycle, and
this is its class. -/
def classOfChain :
    (leftInhomogeneousChains M).X 1 ⟶ (relativeBarChains H M).homology 1 :=
  (leftQuotientπ H.subtype (𝟙 (Rep.res H.subtype M))).f 1 ≫
    ((relativeBarChains H M).iCyclesIso 1 0 (by simp) (d_one_zero H M)).inv ≫
      (relativeBarChains H M).homologyπ 1

@[reassoc (attr := simp)]
lemma d_comp_classOfChain : (leftInhomogeneousChains M).d 2 1 ≫ classOfChain H M = 0 := by
  have h : (relativeBarChains H M).d 2 1 ≫
      ((relativeBarChains H M).iCyclesIso 1 0 (by simp) (d_one_zero H M)).inv =
        (relativeBarChains H M).toCycles 2 1 := by
    rw [Iso.comp_inv_eq]
    exact ((relativeBarChains H M).toCycles_i 2 1).symm
  rw [classOfChain, ← Hom.comm_assoc, reassoc_of% h, toCycles_comp_homologyπ, comp_zero]

@[reassoc (attr := simp)]
lemma leftChainsMap_comp_classOfChain :
    (leftChainsMap H.subtype (𝟙 (Rep.res H.subtype M))).f 1 ≫ classOfChain H M = 0 := by
  rw [classOfChain, ← comp_f_assoc, leftChainsMap_comp_leftQuotientπ, zero_f, zero_comp]

/-- The class of `[g] ⊗ m` in the first homology of the relative left-action bar complex. -/
def mk (g : G) : M.V →ₗ[k] (relativeBarChains H M).homology 1 :=
  (classOfChain H M).hom ∘ₗ lsingle ![g]

lemma mk_apply (g : G) (m : M.V) : mk H M g m = (classOfChain H M).hom (single ![g] m) := (rfl)

variable {H M}

lemma mk_mul_apply (g g' : G) (m : M.V) :
    mk H M (g * g') m = mk H M g (M.ρ g' m) + mk H M g' m := by
  have h := congr($(d_comp_classOfChain H M).hom (single ![g, g'] m))
  rw [leftInhomogeneousChains.d_def, ModuleCat.hom_comp, LinearMap.comp_apply,
    leftInhomogeneousChains.d₂₁_single, map_add, map_sub] at h
  simp only [mk_apply]
  rw [eq_comm, ← sub_eq_zero, ← sub_add_eq_add_sub]
  exact h

lemma mk_eq_zero_of_mem {h : G} (hh : h ∈ H) : mk H M h = 0 := by
  ext m
  have := congr($(leftChainsMap_comp_classOfChain H M).hom (single ![(⟨h, hh⟩ : H)] m))
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, leftChainsMap_f_single] at this
  rw [mk_apply]
  convert this using 3
  · ext i
    fin_cases i
    rfl
  -- The coefficient map is the identity.
  · rfl

variable (H M)

instance : Epi (classOfChain H M) := by
  have : Epi ((leftQuotientπ H.subtype (𝟙 (Rep.res H.subtype M))).f 1) :=
    inferInstanceAs (Epi ((eval _ _ 1).map (leftQuotientπ _ _)))
  rw [classOfChain]
  infer_instance

/-- The map from the `1`-chains of `G` to the presentation `RelativeBarH1 H M`. -/
private def chainToBarH1 :
    (leftInhomogeneousChains M).X 1 ⟶ ModuleCat.of k (RelativeBarH1 H M) :=
  ModuleCat.ofHom (lsum k fun g : Fin 1 → G ↦ RelativeBarH1.mk H M (g 0))

private lemma leftChainsMap_comp_chainToBarH1 :
    (leftChainsMap H.subtype (𝟙 (Rep.res H.subtype M))).f 1 ≫ chainToBarH1 H M = 0 := by
  ext h : 1
  refine ModuleCat.hom_ext (LinearMap.ext fun m ↦ ?_)
  have h1 := leftChainsMap_f_single H.subtype (𝟙 (Rep.res H.subtype M)) h m
  exact (congrArg (chainToBarH1 H M).hom h1).trans ((lsum_single _ _ _ _).trans
    (RelativeBarH1.mk_apply_eq_zero_of_mem (h 0).property _))

private lemma d_comp_chainToBarH1 :
    (leftInhomogeneousChains M).d 2 1 ≫ chainToBarH1 H M = 0 := by
  rw [leftInhomogeneousChains.d_def]
  exact ModuleCat.hom_ext ((leftInhomogeneousChains.lsum_comp_d₂₁_eq_zero_iff _).2
    RelativeBarH1.mk_mul_apply)

/-- The map from the relative `1`-chains to the presentation `RelativeBarH1 H M`. -/
private def relativeChainToBarH1 :
    (relativeBarChains H M).X 1 ⟶ ModuleCat.of k (RelativeBarH1 H M) :=
  (leftQuotientπFIsCokernel _ _ 1).desc (CokernelCofork.ofπ _ (leftChainsMap_comp_chainToBarH1 H M))

private lemma leftQuotientπ_comp_relativeChainToBarH1 :
    (leftQuotientπ H.subtype (𝟙 (Rep.res H.subtype M))).f 1 ≫ relativeChainToBarH1 H M =
      chainToBarH1 H M :=
  (leftQuotientπFIsCokernel _ _ 1).fac _ WalkingParallelPair.one

private lemma d_comp_relativeChainToBarH1 :
    (relativeBarChains H M).d 2 1 ≫ relativeChainToBarH1 H M = 0 := by
  have : Epi ((leftQuotientπ H.subtype (𝟙 (Rep.res H.subtype M))).f 2) :=
    inferInstanceAs (Epi ((eval _ _ 2).map (leftQuotientπ _ _)))
  rw [← cancel_epi ((leftQuotientπ H.subtype (𝟙 (Rep.res H.subtype M))).f 2), Hom.comm_assoc,
    leftQuotientπ_comp_relativeChainToBarH1, d_comp_chainToBarH1, comp_zero]

/-- The map from the homology of the relative bar complex to the presentation. -/
private def homologyToBarH1 :
    (relativeBarChains H M).homology 1 ⟶ ModuleCat.of k (RelativeBarH1 H M) :=
  (relativeBarChains H M).homologyι 1 ≫
    (relativeBarChains H M).descOpcycles (relativeChainToBarH1 H M) 2 (by simp)
      (d_comp_relativeChainToBarH1 H M)

private lemma classOfChain_comp_homologyToBarH1 :
    classOfChain H M ≫ homologyToBarH1 H M = chainToBarH1 H M := by
  simp only [classOfChain, homologyToBarH1, Category.assoc, homology_π_ι_assoc,
    iCyclesIso_inv_hom_id_assoc, p_descOpcycles]
  exact leftQuotientπ_comp_relativeChainToBarH1 H M

private lemma homologyToBarH1_mk (g : G) (m : M.V) :
    (homologyToBarH1 H M).hom (mk H M g m) = RelativeBarH1.mk H M g m := by
  rw [mk_apply, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, classOfChain_comp_homologyToBarH1]
  exact lsum_single _ _ _ _

/-- The map `[g] ⊗ m ↦ [g] ⊗ m` from the presentation to the homology of the relative bar
complex. -/
private def barH1ToHomology :
    ModuleCat.of k (RelativeBarH1 H M) ⟶ (relativeBarChains H M).homology 1 :=
  ModuleCat.ofHom (RelativeBarH1.lift (mk H M) mk_mul_apply fun _ ↦ mk_eq_zero_of_mem)

private lemma barH1ToHomology_mk (g : G) (m : M.V) :
    (barH1ToHomology H M).hom (RelativeBarH1.mk H M g m) = mk H M g m :=
  RelativeBarH1.lift_mk (mk H M) mk_mul_apply (fun _ ↦ mk_eq_zero_of_mem) g m

private lemma chainToBarH1_comp_barH1ToHomology :
    chainToBarH1 H M ≫ barH1ToHomology H M = classOfChain H M := by
  ext g : 1
  refine ModuleCat.hom_ext (LinearMap.ext fun m ↦ ?_)
  have hg : g = ![g 0] := by
    ext i
    fin_cases i
    rfl
  have h1 : (chainToBarH1 H M).hom (single g m) = RelativeBarH1.mk H M (g 0) m :=
    lsum_single _ _ _ _
  refine (congrArg (barH1ToHomology H M).hom h1).trans ((barH1ToHomology_mk H M _ m).trans ?_)
  rw [mk_apply, ← hg]
  rfl

/-- **The first homology of the relative left-action bar complex is `RelativeBarH1`**: the relative
homology `H₁(G, H; M)` is presented by the symbols `[g] ⊗ m`, linear in `m`, with the relations
`[h] ⊗ m = 0` for `h ∈ H` and `[g g'] ⊗ m = [g] ⊗ g' • m + [g'] ⊗ m`. -/
def homologyOneIso :
    (relativeBarChains H M).homology 1 ≅ ModuleCat.of k (RelativeBarH1 H M) where
  hom := homologyToBarH1 H M
  inv := barH1ToHomology H M
  hom_inv_id := by
    rw [← cancel_epi (classOfChain H M), reassoc_of% (classOfChain_comp_homologyToBarH1 H M),
      chainToBarH1_comp_barH1ToHomology, Category.comp_id]
  inv_hom_id := ModuleCat.hom_ext <| RelativeBarH1.hom_ext fun g ↦ LinearMap.ext fun m ↦
    (congrArg (homologyToBarH1 H M).hom (barH1ToHomology_mk H M g m)).trans
      (homologyToBarH1_mk H M g m)

@[simp]
lemma homologyOneIso_hom_mk (g : G) (m : M.V) :
    (homologyOneIso H M).hom.hom (mk H M g m) = RelativeBarH1.mk H M g m :=
  homologyToBarH1_mk H M g m

@[simp]
lemma homologyOneIso_inv_mk (g : G) (m : M.V) :
    (homologyOneIso H M).inv.hom (RelativeBarH1.mk H M g m) = mk H M g m :=
  barH1ToHomology_mk H M g m

/-! ### The connecting map -/

/-- The map `H₁(G, H; M) ⟶ H₀(H; M)` of the long exact sequence of left-action chains sends
`[g] ⊗ m` to the class of `g • m - m`. -/
lemma leftQuotientδ_mk (g : G) (m : M.V) :
    (leftQuotientδ (𝟙 (Rep.res H.subtype M)) H.subtype_injective 0 ≫
        (homologyLeftInhomogeneousChainsIso (Rep.res H.subtype M) 0).hom).hom (mk H M g m) =
      (_root_.groupHomology.H0π (Rep.res H.subtype M)).hom (M.ρ g m - m) := by
  -- Lift `[g] ⊗ m` to a `1`-chain of `G`, whose boundary is `[] ⊗ (g • m - m)`.
  let x₂ : ModuleCat.of k M.V ⟶ (leftInhomogeneousChains M).X 1 := ModuleCat.ofHom (lsingle ![g])
  let x₀ : ModuleCat.of k M.V ⟶ ModuleCat.of k (Rep.res H.subtype M).V :=
    ModuleCat.ofHom (M.ρ g - LinearMap.id)
  let x₁ : ModuleCat.of k M.V ⟶ (leftInhomogeneousChains (Rep.res H.subtype M)).X 0 :=
    x₀ ≫ ModuleCat.ofHom (lsingle ![])
  have hx : x₁ ≫ (leftChainsMap H.subtype (𝟙 (Rep.res H.subtype M))).f 0 =
      x₂ ≫ (leftInhomogeneousChains M).d 1 0 := by
    refine ModuleCat.hom_ext (LinearMap.ext fun m ↦ ?_)
    have h₁ := leftChainsMap_f_single H.subtype (𝟙 (Rep.res H.subtype M)) ![] (M.ρ g m - m)
    have h₂ := leftInhomogeneousChains.d₁₀_single g m
    rw [← leftInhomogeneousChains.d_def] at h₂
    refine h₁.trans (Eq.trans ?_ h₂.symm)
    rw [Subsingleton.elim (H.subtype ∘ ![]) ![]]
    -- The coefficient map is the identity.
    rfl
  have hx₁ : x₁ ≫ (leftInhomogeneousChains (Rep.res H.subtype M)).d 0
      ((ComplexShape.down ℕ).next 0) = 0 := by
    rw [HomologicalComplex.shape _ _ _ (by simp), comp_zero]
  have hx₂ : x₂ ≫ classOfChain H M = (relativeBarChains H M).liftCycles
      (x₂ ≫ (leftQuotientπ H.subtype (𝟙 (Rep.res H.subtype M))).f 1) 0 (by simp)
      ((isZero_X_zero H M).eq_of_tgt _ _) ≫ (relativeBarChains H M).homologyπ 1 := by
    rw [classOfChain, ← Category.assoc, ← Category.assoc]
    congr 1
    rw [← cancel_mono ((relativeBarChains H M).iCycles 1)]
    simp
  have key : (x₂ ≫ classOfChain H M) ≫ leftQuotientδ (𝟙 (Rep.res H.subtype M))
      H.subtype_injective 0 ≫ (homologyLeftInhomogeneousChainsIso (Rep.res H.subtype M) 0).hom =
        x₀ ≫ _root_.groupHomology.H0π (Rep.res H.subtype M) := by
    rw [hx₂, Category.assoc, liftCycles_homologyπ_leftQuotientδ_assoc H.subtype_injective x₂ x₁ hx
      ((isZero_X_zero H M).eq_of_tgt _ _) hx₁]
    exact liftCycles_lsingle_homologyπ_comp_iso_hom x₀ hx₁
  exact congr(ModuleCat.Hom.hom $key m)

/-! ### Functoriality -/

section Functoriality

variable {G' : Type u} [Group G'] {H' : Subgroup G'} {M' : Rep.{u} k G'} {H M}

/-- The chain map `C_*(G, H; M) ⟶ C_*(G', H'; M')`, `[g₁|…|gₙ] ⊗ m ↦ [f g₁|…|f gₙ] ⊗ u m`, induced
by a group homomorphism `f : G →* G'` with `f(H) ≤ H'` and a coefficient map `u : M ⟶ Res_f M'`. -/
def map (f : G →* G') (hf : H ≤ H'.comap f) (u : M ⟶ Rep.res f M') :
    relativeBarChains H M ⟶ relativeBarChains H' M' :=
  leftQuotientMap (a := (f.comp H.subtype).codRestrict H' fun h ↦ hf h.property)
    (α := (Rep.resFunctor H.subtype).map u) (b := f) (β := u) rfl fun _ ↦ rfl

@[reassoc (attr := simp)]
lemma leftQuotientπ_comp_map (f : G →* G') (hf : H ≤ H'.comap f) (u : M ⟶ Rep.res f M') :
    leftQuotientπ H.subtype (𝟙 (Rep.res H.subtype M)) ≫ map f hf u =
      leftChainsMap f u ≫ leftQuotientπ H'.subtype (𝟙 (Rep.res H'.subtype M')) :=
  leftQuotientπ_comp_leftQuotientMap ..

@[simp]
lemma map_id : map (.id G) H.comap_id.ge (𝟙 M) = 𝟙 (relativeBarChains H M) := by
  rw [← cancel_epi (leftQuotientπ H.subtype (𝟙 (Rep.res H.subtype M))), Category.comp_id]
  exact (leftQuotientπ_comp_map (H' := H) (M' := M) (.id G) H.comap_id.ge (𝟙 M)).trans
    (by rw [leftChainsMap_id, Category.id_comp])

@[reassoc]
lemma map_comp_map {G'' : Type u} [Group G''] {H'' : Subgroup G''} {M'' : Rep.{u} k G''}
    (f : G →* G') (hf : H ≤ H'.comap f) (u : M ⟶ Rep.res f M')
    (f' : G' →* G'') (hf' : H' ≤ H''.comap f') (u' : M' ⟶ Rep.res f' M'') :
    map f hf u ≫ map f' hf' u' =
      map (H' := H'') (f'.comp f)
        (by rw [← Subgroup.comap_comap]; exact hf.trans (Subgroup.comap_mono hf'))
        (u ≫ (Rep.resFunctor f).map u') := by
  rw [← cancel_epi (leftQuotientπ H.subtype (𝟙 (Rep.res H.subtype M))),
    leftQuotientπ_comp_map_assoc, leftQuotientπ_comp_map, leftQuotientπ_comp_map,
    leftChainsMap_comp, Category.assoc]

@[reassoc]
lemma classOfChain_comp_homologyMap (f : G →* G') (hf : H ≤ H'.comap f) (u : M ⟶ Rep.res f M') :
    classOfChain H M ≫ homologyMap (map f hf u) 1 =
      (leftChainsMap f u).f 1 ≫ classOfChain H' M' := by
  have h : ((relativeBarChains H M).iCyclesIso 1 0 (by simp) (d_one_zero H M)).inv ≫
      cyclesMap (map f hf u) 1 = (map f hf u).f 1 ≫
        ((relativeBarChains H' M').iCyclesIso 1 0 (by simp) (d_one_zero H' M')).inv := by
    rw [← cancel_mono ((relativeBarChains H' M').iCycles 1)]
    simp
  rw [classOfChain, classOfChain, Category.assoc, Category.assoc, homologyπ_naturality,
    reassoc_of% h, ← comp_f_assoc, leftQuotientπ_comp_map, comp_f_assoc]

@[simp]
lemma homologyMap_mk (f : G →* G') (hf : H ≤ H'.comap f) (u : M ⟶ Rep.res f M') (g : G)
    (m : M.V) :
    (homologyMap (map f hf u) 1).hom (mk H M g m) = mk H' M' (f g) (u.hom m) := by
  have h := congr($(classOfChain_comp_homologyMap f hf u).hom (single ![g] m))
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
    leftChainsMap_f_single] at h
  rw [mk_apply, mk_apply, h]
  congr 2
  ext i
  fin_cases i
  rfl

/-- The presentation `homologyOneIso` is natural in the pair. -/
@[reassoc]
theorem homologyMap_comp_homologyOneIso_hom (f : G →* G') (hf : H ≤ H'.comap f)
    (u : M ⟶ Rep.res f M') :
    homologyMap (map f hf u) 1 ≫ (homologyOneIso H' M').hom =
      (homologyOneIso H M).hom ≫ ModuleCat.ofHom (RelativeBarH1.map f hf u) := by
  rw [← Iso.inv_comp_eq]
  refine ModuleCat.hom_ext (RelativeBarH1.hom_ext fun g ↦ LinearMap.ext fun m ↦ ?_)
  simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply]
  rw [homologyOneIso_inv_mk, homologyMap_mk, homologyOneIso_hom_mk, RelativeBarH1.map_mk]

end Functoriality

end relativeBarChains

/-! ### Comparison with relative group homology -/

/-- **`RelativeBarH1` is the first relative group homology**: the module presented by the symbols
`[g] ⊗ m` is isomorphic to `H₁(G, H; M)`, defined by the mapping cone of Mathlib's inhomogeneous
chains. -/
def relativeBarH1Iso : ModuleCat.of k (RelativeBarH1 H M) ≅
    relativeGroupHomology H.subtype (𝟙 (Rep.res H.subtype M)) 1 :=
  (relativeBarChains.homologyOneIso H M).symm ≪≫
    leftQuotientHomologyIso (𝟙 (Rep.res H.subtype M)) H.subtype_injective 1

/-- Under `relativeBarH1Iso`, the connecting map `TauCeti.relativeGroupHomology.δ` of the mapping
cone sends `[g] ⊗ m` to the class of `m - g • m` in `H₀(H; M)`. -/
theorem δ_relativeBarH1Iso_hom_mk (g : G) (m : M.V) :
    (δ H.subtype (𝟙 (Rep.res H.subtype M)) 0).hom
        ((relativeBarH1Iso H M).hom.hom (RelativeBarH1.mk H M g m)) =
      (_root_.groupHomology.H0π (Rep.res H.subtype M)).hom (m - M.ρ g m) := by
  have h := leftQuotientHomologyIso_hom_comp_δ (𝟙 (Rep.res H.subtype M)) H.subtype_injective 0
  have h' := congr($(h).hom (relativeBarChains.mk H M g m))
  have hm : (relativeBarH1Iso H M).hom.hom (RelativeBarH1.mk H M g m) =
      (leftQuotientHomologyIso (𝟙 (Rep.res H.subtype M)) H.subtype_injective 1).hom.hom
        (relativeBarChains.mk H M g m) := by
    rw [relativeBarH1Iso, Iso.trans_hom, ModuleCat.hom_comp, LinearMap.comp_apply, Iso.symm_hom,
      relativeBarChains.homologyOneIso_inv_mk]
  rw [hm]
  refine h'.trans ?_
  rw [ModuleCat.hom_neg, LinearMap.neg_apply, relativeBarChains.leftQuotientδ_mk, ← map_neg,
    neg_sub]

end TauCeti
