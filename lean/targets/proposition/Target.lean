import Mathlib

noncomputable def ramseyResidue (p x : ℝ) : ℝ := x - (⌊x/p⌋ : ℝ) * p

noncomputable def ramseyCircleGap (p : ℝ) (m : ℕ) (u β : ℝ) : ℝ := by
  classical
  let xs := ((Finset.range m).image fun k =>
    ramseyResidue p (-u*(k : ℝ)^2-β*k)).sort (· ≤ ·)
  let adjacent := (xs.zip xs.tail).map (fun pair => pair.2-pair.1)
  exact (adjacent ++ [p + xs.headD 0 - xs.getLastD 0]).foldl max 0

noncomputable def ramseyMaxGap (p : ℝ) (m : ℕ) (u : ℝ) : ℝ :=
  sSup (Set.range fun β : ℝ => ramseyCircleGap p m u β)

def ramseyRationalCovered (a b p s : ℕ) (lo hi : ℝ) : Prop :=
  let T := (p : ℝ)/2
  ⌈((b : ℝ)*lo-(a : ℝ)*(T-(s : ℝ)))/T⌉ ≤ ⌊((b : ℝ)*hi-(a : ℝ)*s)/T⌋

def ramseyTwentyOneRemainingPairs : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 32) ×ˢ (Finset.Icc 1 524)).filter
    (fun q => q.1.Coprime q.2 ∧ 175*q.1+11*q.2 < 5775)

noncomputable def ramseyTwentyOneScreenIntervals : Finset (ℕ × ℕ × ℝ × ℝ) := by
  classical
  let samples := ((Finset.Icc 9 65).sigma (fun p => Finset.range (5*p)))
  let accepted := samples.filter (fun x =>
    ramseyMaxGap x.1 21 ((x.2 : ℝ)/10) ≤ (((x.1-1)/4 : ℕ) : ℝ))
  exact accepted.image (fun x =>
    let p : ℕ := x.1
    let s : ℕ := (p-1)/4
    let u := (x.2 : ℝ)/10
    let δ := ((s : ℝ)-ramseyMaxGap p 21 u)/100
    (p,s,u-δ,u+δ))

def ramseyTwentyOneFiniteVerification : Prop := by
  classical
  let remaining := ramseyTwentyOneRemainingPairs.filter (fun q =>
    ¬ ∃ (p s : ℕ) (lo hi : ℝ), (p,s,lo,hi) ∈ ramseyTwentyOneScreenIntervals ∧
      ramseyRationalCovered q.1 q.2 p s lo hi)
  exact ramseyTwentyOneRemainingPairs.card = 5262 ∧
    ramseyTwentyOneScreenIntervals.card = 728 ∧
    remaining = {(1,4),(1,8),(1,9),(1,10),(2,11),(2,15),(2,23),(3,4)}

def wishpool_target_prop : Prop :=
  ramseyTwentyOneFiniteVerification
