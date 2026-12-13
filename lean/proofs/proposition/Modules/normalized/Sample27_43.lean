import NatCertificate

private theorem witnessPoints :
    intSortedPoints (27 * maximumGapScale : ℕ) 21
      (43 * (maximumGapScale / 10) : ℕ) 51214363200 =
      [0, 0, 1629547920, 1629547920, 7682154480, 7682154480, 12105213120, 12105213120, 18157819680, 18157819680, 23744841120, 23744841120, 30961410480, 30961410480, 46092926880, 46092926880, 48188059920, 48188059920, 58198140000, 59362102800, 59362102800] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 27 43 51214363200 = 15131516400 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 27 43 0 15131516400 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 27 43 1 15131516400 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 27 43 2 15131516400 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 27 43 3 15131516400 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 27 43 4 15131516400 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 27 43 5 15131516400 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 27 43 6 15131516400 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 27 43 7 15131516400 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 27 43 8 15131516400 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 27 43 9 15131516400 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 27 43 10 15131516400 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 27 43 11 15131516400 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 27 43 12 15131516400 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 27 43 13 15131516400 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 27 43 14 15131516400 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 27 43 15 15131516400 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 27 43 16 15131516400 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 27 43 17 15131516400 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 27 43 18 15131516400 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 27 43 19 15131516400 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 27 43 20 15131516400 = true := by
  decide +kernel

theorem exactSample_27_43 :
    ramseyMaxGap ((27 : ℕ) : ℝ) 21 (((43 : ℕ) : ℝ)/10) =
      ((15131516400 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 27 43 (by decide) 15131516400 51214363200 ?_ witnessGap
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
