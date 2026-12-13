import NatCertificate

private theorem witnessPoints :
    intSortedPoints (62 * maximumGapScale : ℕ) 21
      (11 * (maximumGapScale / 10) : ℕ) 85098613600 =
      [0, 491450960, 3517754240, 10320470160, 16036820800, 21313452160, 23667243600, 37014017040, 38695296640, 47593145600, 48601913360, 51628216640, 53050837840, 53387093760, 56672055440, 56672055440, 87814526800, 92185853760, 108222674560, 118879400640, 122578215760] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 62 11 85098613600 = 31142471360 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 62 11 0 31142471360 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 62 11 1 31142471360 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 62 11 2 31142471360 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 62 11 3 31142471360 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 62 11 4 31142471360 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 62 11 5 31142471360 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 62 11 6 31142471360 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 62 11 7 31142471360 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 62 11 8 31142471360 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 62 11 9 31142471360 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 62 11 10 31142471360 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 62 11 11 31142471360 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 62 11 12 31142471360 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 62 11 13 31142471360 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 62 11 14 31142471360 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 62 11 15 31142471360 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 62 11 16 31142471360 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 62 11 17 31142471360 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 62 11 18 31142471360 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 62 11 19 31142471360 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 62 11 20 31142471360 = true := by
  decide +kernel

theorem exactSample_62_11 :
    ramseyMaxGap ((62 : ℕ) : ℝ) 21 (((11 : ℕ) : ℝ)/10) =
      ((31142471360 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 62 11 (by decide) 31142471360 85098613600 ?_ witnessGap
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
