import NatCertificate

private theorem witnessPoints :
    intSortedPoints (59 * maximumGapScale : ℕ) 21
      (121 * (maximumGapScale / 10) : ℕ) 14200346160 =
      [0, 0, 6518191680, 6518191680, 31194203040, 31194203040, 41902660800, 41902660800, 48886437600, 48886437600, 62853991200, 62853991200, 94979364480, 94979364480, 115930694880, 115930694880, 123380056800, 133622929440, 133622929440, 136882025280, 136882025280] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 59 121 14200346160 = 32125373280 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 59 121 0 32125373280 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 59 121 1 32125373280 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 59 121 2 32125373280 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 59 121 3 32125373280 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 59 121 4 32125373280 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 59 121 5 32125373280 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 59 121 6 32125373280 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 59 121 7 32125373280 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 59 121 8 32125373280 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 59 121 9 32125373280 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 59 121 10 32125373280 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 59 121 11 32125373280 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 59 121 12 32125373280 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 59 121 13 32125373280 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 59 121 14 32125373280 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 59 121 15 32125373280 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 59 121 16 32125373280 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 59 121 17 32125373280 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 59 121 18 32125373280 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 59 121 19 32125373280 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 59 121 20 32125373280 = true := by
  decide +kernel

theorem exactSample_59_121 :
    ramseyMaxGap ((59 : ℕ) : ℝ) 21 (((121 : ℕ) : ℝ)/10) =
      ((32125373280 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 59 121 (by decide) 32125373280 14200346160 ?_ witnessGap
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
