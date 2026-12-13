import NatCertificate

private theorem witnessPoints :
    intSortedPoints (45 * maximumGapScale : ℕ) 21
      (8 * (maximumGapScale / 10) : ℕ) 61690028400 =
      [0, 698377680, 2793510720, 7682154480, 11639628000, 15829894080, 17459442000, 27236729520, 28400692320, 34918884000, 35617261680, 37712394720, 38876357520, 39109150080, 41204283120, 41204283120, 64017954000, 67044257280, 78683885280, 86598832320, 89159550480] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 45 8 61690028400 = 22813670880 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 45 8 0 22813670880 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 45 8 1 22813670880 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 45 8 2 22813670880 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 45 8 3 22813670880 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 45 8 4 22813670880 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 45 8 5 22813670880 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 45 8 6 22813670880 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 45 8 7 22813670880 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 45 8 8 22813670880 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 45 8 9 22813670880 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 45 8 10 22813670880 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 45 8 11 22813670880 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 45 8 12 22813670880 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 45 8 13 22813670880 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 45 8 14 22813670880 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 45 8 15 22813670880 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 45 8 16 22813670880 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 45 8 17 22813670880 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 45 8 18 22813670880 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 45 8 19 22813670880 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 45 8 20 22813670880 = true := by
  decide +kernel

theorem exactSample_45_8 :
    ramseyMaxGap ((45 : ℕ) : ℝ) 21 (((8 : ℕ) : ℝ)/10) =
      ((22813670880 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 45 8 (by decide) 22813670880 61690028400 ?_ witnessGap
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
