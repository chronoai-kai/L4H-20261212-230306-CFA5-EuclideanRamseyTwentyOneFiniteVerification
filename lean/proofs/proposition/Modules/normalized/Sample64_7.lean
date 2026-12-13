import NatCertificate

private theorem witnessPoints :
    intSortedPoints (64 * maximumGapScale : ℕ) 21
      (7 * (maximumGapScale / 10) : ℕ) 41902660800 =
      [0, 0, 7449361920, 7449361920, 8613324720, 8613324720, 13967553600, 47722474800, 47722474800, 58663725120, 58663725120, 73795241520, 73795241520, 86831624880, 86831624880, 104291066880, 104291066880, 105455029680, 105455029680, 136882025280, 136882025280] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 64 7 41902660800 = 33754921200 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 64 7 0 33754921200 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 64 7 1 33754921200 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 64 7 2 33754921200 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 64 7 3 33754921200 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 64 7 4 33754921200 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 64 7 5 33754921200 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 64 7 6 33754921200 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 64 7 7 33754921200 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 64 7 8 33754921200 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 64 7 9 33754921200 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 64 7 10 33754921200 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 64 7 11 33754921200 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 64 7 12 33754921200 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 64 7 13 33754921200 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 64 7 14 33754921200 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 64 7 15 33754921200 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 64 7 16 33754921200 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 64 7 17 33754921200 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 64 7 18 33754921200 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 64 7 19 33754921200 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 64 7 20 33754921200 = true := by
  decide +kernel

theorem exactSample_64_7 :
    ramseyMaxGap ((64 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ)/10) =
      ((33754921200 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 64 7 (by decide) 33754921200 41902660800 ?_ witnessGap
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
