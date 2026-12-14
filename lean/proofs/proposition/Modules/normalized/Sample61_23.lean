import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 1939938000 (.node 1251260010 (.node 862701840 (.node 831402000 (.leaf 543182640) .empty) (.leaf 1163962800)) (.node 1629547920 (.leaf 1544896080) (.leaf 1668346680))) (.node 2793510720 (.node 2405523120 (.node 2149907760 (.leaf 1962108720) .empty) (.leaf 2508986480)) (.node 3026303280 (.leaf 2903780880) (.leaf 3078034960))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 61 23 34918884000) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 3924217440 (.node 3375492120 (.node 3358864080 (.node 3259095840 (.leaf 3092815440) .empty) (.leaf 3362559200)) (.node 3745843920 (.leaf 3647083440) (.leaf 3918674760))) (.node 4500656160 (.node 4423058640 (.leaf 4216131920) (.leaf 4489570800)) (.node 4626752130 (.leaf 4505220720) (.leaf 4888643760))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 61 23 34918884000) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 3084501420 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 61 23 34918884000) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 6285399120 (.node 5946791760 (.node 5650510320 (.node 5620277520 (.leaf 5054924160) .empty) (.leaf 5886326160)) (.node 6181935760 (.leaf 6169002840) (.leaf 6185630880))) (.node 6858426960 (.node 6518191680 (.leaf 6459993540) (.leaf 6750984240)) (.node 7017032880 (.leaf 6860533680) (.leaf 7073312400))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 61 23 34918884000) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 8147739600 (.node 7717968720 (.node 7503083280 (.node 7294166880 (.leaf 7288197840) .empty) (.leaf 7578691120)) (.node 7876148280 (.leaf 7851458160) (.leaf 7932854160))) (.node 8613324720 (.node 8362625040 (.leaf 8293234950) (.leaf 8432263840)) (.node 9001312320 (.leaf 8716788080) (.leaf 9215846640))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 61 23 34918884000) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 7143055920 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 61 23 34918884000) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 5043838800 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 61 23 34918884000) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 10126476360 (.node 9835485660 (.node 9544494960 (.node 9389299920 (.leaf 9285836560) .empty) (.leaf 9777287520)) (.node 10010080080 (.leaf 9854885040) (.leaf 10052406000))) (.node 10417467060 (.node 10377647280 (.node 10348687440 (.leaf 10242872640) .empty) (.leaf 10409153040)) (.node 10630860240 (.leaf 10503052560) (.leaf 11251640400))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 61 23 34918884000) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 12858365520 (.node 12376804440 (.node 11959717770 (.node 11872420560 (.leaf 11539859760) .empty) (.leaf 12253353840)) (.node 12648395760 (.leaf 12549635280) (.leaf 12670566480))) (.node 13501968480 (.node 13113980880 (.leaf 12936615120) (.leaf 13217444240)) (.node 13734761040 (.leaf 13618364760) (.leaf 13786492720))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 61 23 34918884000) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 11406835440 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 61 23 34918884000) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 14924589680 (.node 14454301680 (.node 14083949880 (.node 14071016960 (.leaf 14067321840) .empty) (.leaf 14355541200)) (.node 14627132520 (.leaf 14616922320) (.leaf 14632675200))) (.node 15213678480 (.node 15198028560 (.leaf 15131516400) (.leaf 15209113920)) (.node 15597101520 (.leaf 15335209890) (.leaf 15752296560))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 61 23 34918884000) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 17459442000 (.node 16877460600 (.node 16594783920 (.node 16328735280 (.leaf 16321345040) .empty) (.leaf 16655249520)) (.node 17168451300 (.leaf 16993856880) (.leaf 17226649440))) (.node 17781770160 (.node 17614637040 (.leaf 17568991440) (.leaf 17725490640)) (.node 17996655600 (.leaf 17851513680) (.leaf 18002624640))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 61 23 34918884000) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 15763381920 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 61 23 34918884000) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 13792959180 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 61 23 34918884000) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 9278446320 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 61 23 34918884000) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 19140721600 (.node 18641311920 (.node 18559915920 (.node 18426426480 (.leaf 18287148880) .empty) (.leaf 18584606040)) (.node 19001692710 (.leaf 18856197360) (.leaf 19071082800))) (.node 19986904080 (.node 19425245840 (.node 19321782480 (.leaf 19285968240) .empty) (.leaf 19709770080)) (.node 20097757680 (.leaf 19994294320) (.leaf 20252952720))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 61 23 34918884000) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 21211510320 (.node 20834934120 (.node 20718537840 (.node 20563342800 (.leaf 20543943420) .empty) (.leaf 20760863760)) (.node 21057145200 (.leaf 20951330400) (.leaf 21117610800))) (.node 22115293200 (.node 21960098160 (.leaf 21339318000) (.leaf 22090788720)) (.node 22377184830 (.leaf 22248317520) (.leaf 22580878320))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 61 23 34918884000) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 20485745280 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 61 23 34918884000) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 23919435540 (.node 23379024240 (.node 23258093040 (.node 23085262200 (.leaf 23079719520) .empty) (.leaf 23356853520)) (.node 23645072880 (.leaf 23566823280) (.leaf 23822438640))) (.node 24443218800 (.node 23977633680 (.leaf 23925902000) (.leaf 24210426240)) (.node 24501416940 (.leaf 24494950480) (.leaf 24775779600))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 61 23 34918884000) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 26043667650 (.node 25459040880 (.node 25335590280 (.node 25325380080 (.leaf 25162759440) .empty) (.leaf 25341132960)) (.node 25906486320 (.leaf 25839974160) (.leaf 25922136240))) (.node 26471839680 (.node 26305559280 (.leaf 26172534960) (.leaf 26460754320)) (.node 27081534480 (.leaf 27029802800) (.leaf 27209342160))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 61 23 34918884000) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 25063998960 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 61 23 34918884000) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 22961811600 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 61 23 34918884000) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 28433948400 (.node 27876909060 (.node 27702314640 (.node 27585918360 (.leaf 27363707280) .empty) (.leaf 27818710920)) (.node 28167899760 (.leaf 27935107200) (.leaf 28323094800))) (.node 28995606640 (.node 28711082400 (.leaf 28705113360) (.leaf 28919998800)) (.node 29349769680 (.leaf 29134884240) (.leaf 29564655120))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 61 23 34918884000) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 30702752080 (.node 30133703600 (.node 29994426000 (.node 29849179360 (.leaf 29779540560) .empty) (.leaf 30030240240)) (.node 30418227840 (.leaf 30209311440) (.leaf 30695361840))) (.node 31252401180 (.node 30961410480 (.leaf 30806215440) (.leaf 31194203040)) (.node 31426995600 (.leaf 31271800560) (.leaf 31469321520))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 61 23 34918884000) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 29710150470 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 61 23 34918884000) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 32823750960 (.node 32047775760 (.node 31826068560 (.node 31765602960 (.leaf 31659788160) .empty) (.leaf 31919968080)) (.node 32668555920 (.leaf 32099507440) (.leaf 32799246480))) (.node 33289336080 (.node 33085642590 (.leaf 32956775280) (.leaf 33222823920)) (.node 33788177280 (.leaf 33670269360) (.leaf 33793719960))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 61 23 34918884000) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 70128758700 (.node 34634359760 (.node 34353530640 (.node 34275281040 (.leaf 34065311280) .empty) (.leaf 34627893300)) (.node 34918884000 (.leaf 34686091440) (.leaf 69915365520))) (.node 70303353120 (.node 70168578480 (.leaf 70137072720) (.leaf 70197538320)) (.node 70493819760 (.leaf 70419749400) (.leaf 70536145680))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 61 23 34918884000) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 33966550800 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 61 23 34918884000) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 31543391880 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 61 23 34918884000) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 27303241680 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 61 23 34918884000) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 18211541040 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 61 23 34918884000) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 72252990810 (.node 71330379120 (.node 71260389200 (.node 71156925840 (.leaf 70710740100) .empty) (.leaf 71267779440)) (.node 71829437680 (.leaf 71544913440) (.leaf 71932901040))) (.node 72828257040 (.node 72670077480 (.node 72613371600 (.leaf 72398486160) .empty) (.leaf 72694767600)) (.node 73258027920 (.leaf 73043142480) (.leaf 73472913360))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 61 23 34918884000) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 74364290000 (.node 74028034080 (.node 73795241520 (.node 73687798800 (.leaf 73685692080) .empty) (.leaf 73902684240)) (.node 74260826640 (.leaf 74086232220) (.leaf 74360594880))) (.node 74599434000 (.node 74407853520 (.leaf 74377222920) (.leaf 74416021680)) (.node 74920405560 (.leaf 74895715440) (.leaf 74925948240))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 61 23 34918884000) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 73529192880 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 61 23 34918884000) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 76330093840 (.node 76041005040 (.node 75628482930 (.node 75502386960 (.leaf 75491301600) .empty) (.leaf 75657582000)) (.node 76056654960 (.leaf 76045569600) (.leaf 76123167120))) (.node 77096663280 (.node 76800381840 (.leaf 76622008320) (.leaf 76899142320)) (.node 77183666560 (.leaf 77170733640) (.leaf 77187361680))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 61 23 34918884000) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 78140702640 (.node 77519922480 (.node 77461724340 (.node 77453410320 (.leaf 77328210960) .empty) (.leaf 77468190800)) (.node 77752715040 (.leaf 77642444880) (.leaf 78037239280))) (.node 78877879080 (.node 78584117040 (.leaf 78295897680) (.leaf 78606287760)) (.node 79001329680 (.leaf 78916677840) (.leaf 79294965750))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 61 23 34918884000) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 77287129920 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 61 23 34918884000) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 75191996880 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 61 23 34918884000) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 80845530480 (.node 80546225760 (.node 79714823760 (.node 79683523920 (.leaf 79433994640) .empty) (.leaf 80003043120)) (.node 80779018320 (.leaf 80623823280) (.leaf 80837216460))) (.node 81399798480 (.node 81202277520 (.node 81128207160 (.leaf 81011810880) .empty) (.leaf 81244603440)) (.node 81881719920 (.leaf 81419197860) (.leaf 81968846960))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 61 23 34918884000) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 83403225360 (.node 82961448570 (.node 82537895440 (.node 82253371200 (.leaf 82038836880) .empty) (.leaf 82641358800)) (.node 83321829360 (.leaf 83106943920) (.leaf 83378535240))) (.node 83938345920 (.node 83751600240 (.leaf 83536714800) (.leaf 83882919120)) (.node 84181371120 (.leaf 83966485680) (.leaf 84237650640))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 61 23 34918884000) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 81976237200 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 61 23 34918884000) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 85072747760 (.node 84736491840 (.node 84611142000 (.node 84503699280 (.leaf 84396256560) .empty) (.leaf 84620095560)) (.node 84826027440 (.leaf 84794689980) (.leaf 85069052640))) (.node 85307891760 (.node 85116311280 (.leaf 85085680680) (.leaf 85124479440)) (.node 85628863320 (.leaf 85604173200) (.leaf 85634406000))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 61 23 34918884000) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 86831624880 (.node 86366039760 (.node 86210844720 (.node 86199759360 (.leaf 85900454640) .empty) (.leaf 86336940690)) (.node 86754027360 (.leaf 86469503120) (.leaf 86765112720))) (.node 87330466080 (.node 87038551600 (.leaf 87031161360) (.leaf 87323075840)) (.node 87607600080 (.leaf 87508839600) (.leaf 87805121040))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 61 23 34918884000) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 85681355760 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 61 23 34918884000) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 84394149840 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 61 23 34918884000) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 79382262960 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 61 23 34918884000) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 89004355440 (.node 88176648560 (.node 88161868080 (.node 88036668720 (.leaf 87995587680) .empty) (.leaf 88170182100)) (.node 88461172800 (.leaf 88228380240) (.leaf 88849160400))) (.node 89709787440 (.node 89586336840 (.node 89355586320 (.leaf 89292574800) .empty) (.leaf 89625135600)) (.node 90006068880 (.leaf 90003423510) (.leaf 90090720720))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 61 23 34918884000) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 91836664920 (.node 91487476080 (.node 90711500880 (.node 90423281520 (.leaf 90391981680) .empty) (.leaf 91254683520)) (.node 91553988240 (.leaf 91545674220) (.leaf 91720268640))) (.node 92590177680 (.node 91953061200 (.leaf 91910735280) (.leaf 92108256240)) (.node 92684694960 (.leaf 92677304720) (.leaf 92747294640))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 61 23 34918884000) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 90142452400 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 61 23 34918884000) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 94245172560 (.node 94034500560 (.node 93378915630 (.node 93349816560 (.leaf 93246353200) .empty) (.leaf 93815401680)) (.node 94086993000 (.leaf 94081450320) (.leaf 94111683120))) (.node 94674943440 (.node 94591376880 (.leaf 94460058000) (.leaf 94646803680)) (.node 94921166340 (.leaf 94889828880) (.leaf 94979364480))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 61 23 34918884000) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 96016349520 (.node 95534485200 (.node 95444949600 (.node 95319599760 (.leaf 95212157040) .empty) (.leaf 95503147740)) (.node 95777510400 (.leaf 95749370640) (.leaf 95832937200))) (.node 96389813520 (.node 96337321080 (.leaf 96312630960) (.leaf 96342863760)) (.node 96829452720 (.leaf 96608912400) (.leaf 96908217120))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 61 23 34918884000) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 95104714320 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 61 23 34918884000) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 92961828960 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 61 23 34918884000) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 98316057840 (.node 97739619120 (.node 97462485120 (.node 97177960880 (.leaf 97074497520) .empty) (.leaf 97473570480)) (.node 98031533600 (.leaf 97747009360) (.leaf 98217297360))) (.node 98745126480 (.node 98587649160 (.leaf 98513578800) (.leaf 98704045440)) (.node 98870325840 (.leaf 98820441720) (.leaf 98878639860))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 61 23 34918884000) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 100711881270 (.node 100001032560 (.node 99557618160 (.node 99169630560 (.leaf 98936838000) .empty) (.leaf 99712813200)) (.node 100333593360 (.leaf 100064044080) (.leaf 100418245200))) (.node 101100439440 (.node 100799178480 (.leaf 100714526640) (.leaf 100850910160)) (.node 101419958640 (.leaf 101131739280) (.leaf 101963141280))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 61 23 34918884000) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 98885106320 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 61 23 34918884000) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 102816714000 (.node 102428726400 (.node 102262446000 (.node 102254131980 (.leaf 102247665520) .empty) (.leaf 102387645360)) (.node 102619193040 (.leaf 102545122680) (.leaf 102661518960))) (.node 103393152720 (.node 103101238240 (.leaf 102915474480) (.leaf 103385762480)) (.node 103954810960 (.leaf 103670286720) (.leaf 104058274320))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 61 23 34918884000) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 105299834640 (.node 104789908080 (.node 104523859440 (.node 104303319120 (.leaf 104224554720) .empty) (.leaf 104742958320)) (.node 104820140880 (.leaf 104795450760) (.leaf 105168515760))) (.node 105629624100 (.node 105383401200 (.leaf 105355261440) (.leaf 105598286640)) (.node 105813172080 (.leaf 105687822240) (.leaf 105920614800))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 61 23 34918884000) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 104087373390 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 61 23 34918884000) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 102195933840 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 61 23 34918884000) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 97045398450 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 61 23 34918884000) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 87879191400 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 61 23 34918884000) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 70691340720 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 61 23 34918884000) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (61 * maximumGapScale : ℕ) 21
      (23 * (maximumGapScale / 10) : ℕ) 29564655120 =
      [0, 2327925600, 2327925600, 5121436320, 5121436320, 10242872640, 10242872640, 20951330400, 20951330400, 55870214400, 55870214400, 61457235840, 61457235840, 80080640640, 80080640640, 98704045440, 98704045440, 107084577600, 107084577600, 130829418720, 130829418720] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 61 23 29564655120 = 34918884000 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 61 23 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 61 23 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 61 23 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 61 23 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 61 23 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 61 23 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 61 23 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 61 23 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 61 23 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 61 23 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 61 23 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 61 23 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 61 23 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 61 23 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 61 23 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 61 23 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 61 23 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 61 23 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 61 23 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 61 23 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 61 23 20 phases = true := by
  decide +kernel

theorem exactSample_61_23 :
    ramseyMaxGap ((61 : ℕ) : ℝ) 21 (((23 : ℕ) : ℝ)/10) =
      ((34918884000 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 61 23 (by decide) 34918884000 29564655120 phases ?_ phasesBound witnessGap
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
