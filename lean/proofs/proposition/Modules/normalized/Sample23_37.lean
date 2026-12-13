import NatCertificate

private theorem witnessPoints :
    intSortedPoints (23 * maximumGapScale : ℕ) 21
      (37 * (maximumGapScale / 10) : ℕ) 31892580720 =
      [0, 0, 2327925600, 3724680960, 6983776800, 8380532160, 8846117280, 13036383360, 15364308960, 20485745280, 32590958400, 32590958400, 33987713760, 36781224480, 39574735200, 40971490560, 46558512000, 50283192960, 50748778080, 51214363200, 52611118560] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 23 37 31892580720 = 12105213120 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 23 37 0 12105213120 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 23 37 1 12105213120 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 23 37 2 12105213120 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 23 37 3 12105213120 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 23 37 4 12105213120 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 23 37 5 12105213120 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 23 37 6 12105213120 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 23 37 7 12105213120 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 23 37 8 12105213120 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 23 37 9 12105213120 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 23 37 10 12105213120 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 23 37 11 12105213120 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 23 37 12 12105213120 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 23 37 13 12105213120 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 23 37 14 12105213120 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 23 37 15 12105213120 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 23 37 16 12105213120 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 23 37 17 12105213120 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 23 37 18 12105213120 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 23 37 19 12105213120 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 23 37 20 12105213120 = true := by
  decide +kernel

theorem exactSample_23_37 :
    ramseyMaxGap ((23 : ℕ) : ℝ) 21 (((37 : ℕ) : ℝ)/10) =
      ((12105213120 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 23 37 (by decide) 12105213120 31892580720 ?_ witnessGap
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
