import NatCertificate

private theorem witnessPoints :
    intSortedPoints (49 * maximumGapScale : ℕ) 21
      (59 * (maximumGapScale / 10) : ℕ) 4423058640 =
      [0, 465585120, 6983776800, 16761064320, 22348085760, 33056543520, 37246809600, 49352022720, 50283192960, 61922820960, 63319576320, 65181916800, 90789098400, 90789098400, 91254683520, 94513779360, 95910534720, 97772875200, 102428726400, 104756652000, 112206013920] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 49 59 4423058640 = 25607181600 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 49 59 0 25607181600 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 49 59 1 25607181600 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 49 59 2 25607181600 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 49 59 3 25607181600 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 49 59 4 25607181600 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 49 59 5 25607181600 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 49 59 6 25607181600 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 49 59 7 25607181600 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 49 59 8 25607181600 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 49 59 9 25607181600 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 49 59 10 25607181600 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 49 59 11 25607181600 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 49 59 12 25607181600 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 49 59 13 25607181600 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 49 59 14 25607181600 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 49 59 15 25607181600 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 49 59 16 25607181600 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 49 59 17 25607181600 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 49 59 18 25607181600 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 49 59 19 25607181600 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 49 59 20 25607181600 = true := by
  decide +kernel

theorem exactSample_49_59 :
    ramseyMaxGap ((49 : ℕ) : ℝ) 21 (((59 : ℕ) : ℝ)/10) =
      ((25607181600 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 49 59 (by decide) 25607181600 4423058640 ?_ witnessGap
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
