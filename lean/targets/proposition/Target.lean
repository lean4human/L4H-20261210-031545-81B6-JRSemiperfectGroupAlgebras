import Mathlib

/-- A finitely generated left module used as a generator of the Grothendieck group. -/
structure JRConjecture9.FGModule (R : Type) [Ring R] where
  carrier : Type
  [addCommGroup : AddCommGroup carrier]
  [module : Module R carrier]
  [finite : Module.Finite R carrier]

instance JRConjecture9.FGModule.instAddCommGroup {R : Type} [Ring R]
    (M : JRConjecture9.FGModule R) : AddCommGroup M.carrier := M.addCommGroup

instance JRConjecture9.FGModule.instModule {R : Type} [Ring R]
    (M : JRConjecture9.FGModule R) : Module R M.carrier := M.module

instance JRConjecture9.FGModule.instFinite {R : Type} [Ring R]
    (M : JRConjecture9.FGModule R) : Module.Finite R M.carrier := M.finite

/-- Isomorphism and short exact sequence relations for the Grothendieck group. -/
inductive JRConjecture9.Relation {R : Type} [Ring R] :
    FreeAbelianGroup (JRConjecture9.FGModule R) → Prop
  | iso (X Y : JRConjecture9.FGModule R) (e : X.carrier ≃ₗ[R] Y.carrier) :
      JRConjecture9.Relation (FreeAbelianGroup.of X - FreeAbelianGroup.of Y)
  | exact (X Y Z : JRConjecture9.FGModule R)
      (f : X.carrier →ₗ[R] Y.carrier) (g : Y.carrier →ₗ[R] Z.carrier)
      (hf : Function.Injective f) (hg : Function.Surjective g)
      (h : LinearMap.range f = LinearMap.ker g) :
      JRConjecture9.Relation
        (FreeAbelianGroup.of Y - (FreeAbelianGroup.of X + FreeAbelianGroup.of Z))

def JRConjecture9.relations (R : Type) [Ring R] :
    AddSubgroup (FreeAbelianGroup (JRConjecture9.FGModule R)) :=
  AddSubgroup.closure {x | JRConjecture9.Relation x}

abbrev JRConjecture9.G0 (R : Type) [Ring R] :=
  FreeAbelianGroup (JRConjecture9.FGModule R) ⧸ JRConjecture9.relations R

def JRConjecture9.moduleClass {R : Type} [Ring R] (M : JRConjecture9.FGModule R) :
    JRConjecture9.G0 R :=
  QuotientAddGroup.mk' (JRConjecture9.relations R) (FreeAbelianGroup.of M)

def JRConjecture9.primeAt (p : ℕ) : Ideal ℤ := Ideal.span {(p : ℤ)}

instance JRConjecture9.instPrimeAt (p : ℕ) [Fact p.Prime] : (JRConjecture9.primeAt p).IsPrime :=
  Ideal.isPrime_span_singleton_of_prime
    (Int.prime_iff_natAbs_prime.mpr (by simpa using (Fact.out : p.Prime)))

abbrev JRConjecture9.LocalAt (p : ℕ) [Fact p.Prime] :=
  Localization.AtPrime (JRConjecture9.primeAt p)

noncomputable def JRConjecture9.residueAt (p : ℕ) [Fact p.Prime] :
    JRConjecture9.LocalAt p →+* ZMod p :=
  IsLocalization.lift (g := Int.castRingHom (ZMod p))
    fun (y : (JRConjecture9.primeAt p).primeCompl) => by
      rw [isUnit_iff_ne_zero]
      intro hy
      exact y.property (show (y : ℤ) ∈ JRConjecture9.primeAt p from
        Ideal.mem_span_singleton.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hy))

/-- A finite free lattice with a group action in a chosen basis. -/
structure JRConjecture9.BasedLattice (O G : Type) [CommRing O] [Group G] where
  ι : Type
  [fintype : Fintype ι]
  [decEq : DecidableEq ι]
  action : G →* Matrix ι ι O

instance JRConjecture9.BasedLattice.instFintype {O G : Type} [CommRing O] [Group G]
    (L : JRConjecture9.BasedLattice O G) : Fintype L.ι := L.fintype

instance JRConjecture9.BasedLattice.instDecidableEq {O G : Type} [CommRing O] [Group G]
    (L : JRConjecture9.BasedLattice O G) : DecidableEq L.ι := L.decEq

/-- Scalar extension acts entrywise on the matrices in the chosen basis. -/
noncomputable def JRConjecture9.BasedLattice.extend {O G S : Type}
    [CommRing O] [Group G] [CommRing S]
    (L : JRConjecture9.BasedLattice O G) (f : O →+* S) :
    Representation S G (L.ι → S) :=
  (LinearMap.toMatrixAlgEquiv' :
    ((L.ι → S) →ₗ[S] (L.ι → S)) ≃ₐ[S] Matrix L.ι L.ι S).symm.toMonoidHom.comp
      (f.mapMatrix.toMonoidHom.comp L.action)

noncomputable abbrev JRConjecture9.BasedLattice.extendedModule {O G S : Type}
    [CommRing O] [Group G] [CommRing S]
    (L : JRConjecture9.BasedLattice O G) (f : O →+* S) :
    JRConjecture9.FGModule (MonoidAlgebra S G) := by
  let σ := L.extend f
  letI : Module.Finite (MonoidAlgebra S G) σ.asModule :=
    Module.Finite.of_restrictScalars_finite S (MonoidAlgebra S G) σ.asModule
  exact ⟨σ.asModule⟩

/-- Every positive Cartan class is the class of the reduction of a lattice. -/
def JRConjecture9.PositiveInclusion (G : Type) [Group G] (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ P : JRConjecture9.FGModule (MonoidAlgebra (ZMod p) G),
    Module.Projective (MonoidAlgebra (ZMod p) G) P.carrier →
    ∃ L : JRConjecture9.BasedLattice (JRConjecture9.LocalAt p) G,
      JRConjecture9.moduleClass (L.extendedModule (JRConjecture9.residueAt p)) =
        JRConjecture9.moduleClass P

/-- The semiperfectness criterion for these group algebras from Proposition 7(2). -/
def JRConjecture9.LiftsResidueIdempotents (G : Type) [Group G]
    (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ e : MonoidAlgebra (ZMod p) G, e * e = e →
    ∃ lift : MonoidAlgebra (JRConjecture9.LocalAt p) G, lift * lift = lift ∧
      ∀ g : G, JRConjecture9.residueAt p (MonoidAlgebra.coeffEquiv lift g) =
        MonoidAlgebra.coeffEquiv e g

/-- Johnston–Rumynin Conjecture 9 for finite groups and prime numbers. -/
def wishpool_target_prop : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (p : ℕ) [Fact p.Prime],
    JRConjecture9.LiftsResidueIdempotents G p ↔ JRConjecture9.PositiveInclusion G p
