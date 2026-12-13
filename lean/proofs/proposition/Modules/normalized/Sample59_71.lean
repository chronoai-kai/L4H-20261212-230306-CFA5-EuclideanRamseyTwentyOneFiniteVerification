import NatCertificate

private theorem witnessPoints :
    intSortedPoints (59 * maximumGapScale : ℕ) 21
      (71 * (maximumGapScale / 10) : ℕ) 5553765360 =
      [0, 7648898400, 18822941280, 25540669440, 38776589280, 43565464800, 58397676480, 60126992640, 73429424640, 75025716480, 77154105600, 108414820800, 108414820800, 109279478880, 112671599040, 115265573280, 116396280000, 122049813600, 125375421600, 133888978080, 136549464480] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 59 71 5553765360 = 31260715200 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 59 71 0 31260715200 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 59 71 1 31260715200 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 59 71 2 31260715200 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 59 71 3 31260715200 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 59 71 4 31260715200 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 59 71 5 31260715200 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 59 71 6 31260715200 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 59 71 7 31260715200 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 59 71 8 31260715200 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 59 71 9 31260715200 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 59 71 10 31260715200 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 59 71 11 31260715200 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 59 71 12 31260715200 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 59 71 13 31260715200 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 59 71 14 31260715200 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 59 71 15 31260715200 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 59 71 16 31260715200 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 59 71 17 31260715200 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 59 71 18 31260715200 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 59 71 19 31260715200 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 59 71 20 31260715200 = true := by
  decide +kernel

theorem exactSample_59_71 :
    ramseyMaxGap ((59 : ℕ) : ℝ) 21 (((71 : ℕ) : ℝ)/10) =
      ((31260715200 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 59 71 (by decide) 31260715200 5553765360 ?_ witnessGap
  intro column
  fin_cases column
  · exact cover_0
  · exact cover_1
  · exact cover_2
  · exact cover_3
  · exact cover_4
  · exact cover_5
  · exact cover_6
  · exact cover_7
  · exact cover_8
  · exact cover_9
  · exact cover_10
  · exact cover_11
  · exact cover_12
  · exact cover_13
  · exact cover_14
  · exact cover_15
  · exact cover_16
  · exact cover_17
  · exact cover_18
  · exact cover_19
  · exact cover_20
