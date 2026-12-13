import NatCertificate

private theorem witnessPoints :
    intSortedPoints (65 * maximumGapScale : ℕ) 21
      (7 * (maximumGapScale / 10) : ℕ) 43066623600 =
      [0, 0, 5121436320, 5121436320, 7449361920, 7449361920, 11639628000, 46558512000, 46558512000, 58663725120, 58663725120, 72631278720, 72631278720, 85667662080, 85667662080, 104291066880, 104291066880, 106618992480, 106618992480, 136882025280, 136882025280] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 65 7 43066623600 = 34918884000 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 65 7 0 34918884000 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 65 7 1 34918884000 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 65 7 2 34918884000 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 65 7 3 34918884000 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 65 7 4 34918884000 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 65 7 5 34918884000 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 65 7 6 34918884000 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 65 7 7 34918884000 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 65 7 8 34918884000 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 65 7 9 34918884000 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 65 7 10 34918884000 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 65 7 11 34918884000 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 65 7 12 34918884000 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 65 7 13 34918884000 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 65 7 14 34918884000 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 65 7 15 34918884000 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 65 7 16 34918884000 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 65 7 17 34918884000 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 65 7 18 34918884000 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 65 7 19 34918884000 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 65 7 20 34918884000 = true := by
  decide +kernel

theorem exactSample_65_7 :
    ramseyMaxGap ((65 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ)/10) =
      ((34918884000 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 65 7 (by decide) 34918884000 43066623600 ?_ witnessGap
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
