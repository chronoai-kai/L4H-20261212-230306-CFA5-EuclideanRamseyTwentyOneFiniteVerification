import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 1241560320 (.node 529074000 (.node 317444400 (.node 232792560 (.leaf 161164080) .empty) (.leaf 465585120)) (.node 698377680 (.leaf 669278610) (.leaf 841634640))) (.node 1962108720 (.node 1629547920 (.node 1522105200 (.leaf 1465223760) .empty) (.leaf 1762572240)) (.node 2161645200 (.leaf 2036934900) (.leaf 2250328080))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 61 11 32953080160) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 3663419760 (.node 3181498320 (.node 2983977360 (.node 2832309480 (.leaf 2793510720) .empty) (.leaf 3026303280)) (.node 3388425040 (.leaf 3195606960) (.leaf 3404591190))) (.node 4423058640 (.node 4009205200 (.leaf 3802278480) (.leaf 4216131920)) (.node 4622595120 (.leaf 4522826880) (.leaf 4629985360))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 61 11 32953080160) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 2361181680 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 61 11 32953080160) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 5790714930 (.node 5354228880 (.node 5043838800 (.node 4772247480 (.leaf 4722363360) .empty) (.leaf 5282600400)) (.node 5587021440 (.leaf 5438880720) (.leaf 5650510320))) (.node 6362996640 (.node 5963070960 (.leaf 5819814000) (.leaf 6015849840)) (.node 6643541520 (.leaf 6586660080) (.leaf 6750984240))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 61 11 32953080160) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 7928640720 (.node 7283081520 (.node 7083545040 (.node 6884008560 (.leaf 6809182380) .empty) (.leaf 7158371220)) (.node 7371764400 (.leaf 7324012080) (.leaf 7604556960))) (.node 8302934640 (.node 8105413680 (.leaf 7953745800) (.leaf 8147739600)) (.node 8380532160 (.leaf 8317043280) (.leaf 8509861360))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 61 11 32953080160) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 6776850080 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 61 11 32953080160) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 4696932240 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 61 11 32953080160) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 10165275120 (.node 9744031440 (.node 9544494960 (.node 9337568240 (.leaf 9130641520) .empty) (.leaf 9644263200)) (.node 9818368560 (.leaf 9751421680) (.leaf 9893683800))) (.node 10771946640 (.node 10560317040 (.node 10475665200 (.leaf 10404036720) .empty) (.leaf 10708457760)) (.node 10941250320 (.leaf 10912151250) (.leaf 11084507280))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 61 11 32953080160) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 12204981360 (.node 11872420560 (.node 11717225520 (.node 11484432960 (.leaf 11137286160) .empty) (.leaf 11764977840)) (.node 11930618700 (.leaf 11898286400) (.leaf 12005444880))) (.node 12493200720 (.node 12404517840 (.leaf 12279807540) (.leaf 12445448400)) (.node 12725993280 (.leaf 12687194520) (.leaf 13050077040))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 61 11 32953080160) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 11135244120 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 61 11 32953080160) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 14566163040 (.node 13501968480 (.node 13438479600 (.node 13269175920 (.leaf 13226850000) .empty) (.leaf 13489716240)) (.node 14316742440 (.leaf 14045151120) (.leaf 14459004560))) (.node 14872858000 (.node 14765699520 (.leaf 14665931280) (.leaf 14865467760)) (.node 15015120120 (.leaf 14939804880) (.leaf 15286711440))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 61 11 32953080160) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 16605869280 (.node 16105012560 (.node 16033587570 (.node 15893382960 (.leaf 15829894080) .empty) (.leaf 16062686640)) (.node 16256680440 (.leaf 16205943600) (.leaf 16281785520))) (.node 16993856880 (.node 16886414160 (.leaf 16838661840) (.leaf 16927344720)) (.node 17052055020 (.leaf 17019722720) (.leaf 17126881200))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 61 11 32953080160) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 15597101520 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 61 11 32953080160) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 13075182120 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 61 11 32953080160) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 8923714800 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 61 11 32953080160) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 18348286320 (.node 17847429600 (.node 17566884720 (.node 17525954160 (.leaf 17401243860) .empty) (.leaf 17614637040)) (.node 18196618440 (.leaf 18171513360) (.leaf 18247355280))) (.node 18623404800 (.node 18559915920 (.node 18419711310 (.leaf 18390612240) .empty) (.leaf 18611152560)) (.node 19438178760 (.leaf 19166587440) (.leaf 19580440880))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 61 11 32953080160) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 40117917840 (.node 39999239280 (.node 39923924040 (.node 39652332720 (.leaf 19787367600) .empty) (.leaf 39973808160)) (.node 40073576400 (.leaf 40066186160) (.leaf 40094041680))) (.node 40686966320 (.node 40273112880 (.leaf 40173344640) (.leaf 40480039600)) (.node 41032751760 (.leaf 40893893040) (.leaf 41087886840))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 61 11 32953080160) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 19687599360 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 61 11 32953080160) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 42135453360 (.node 41712194160 (.node 41514673200 (.node 41341219920 (.leaf 41307746480) .empty) (.leaf 41669868240)) (.node 41902660800 (.leaf 41863862040) (.leaf 41923823760))) (.node 42659236620 (.node 42334989840 (.leaf 42310047780) (.leaf 42534526320)) (.node 42933599280 (.leaf 42734062800) (.leaf 43066623600))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 61 11 32953080160) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 44463378960 (.node 43997793840 (.node 43454611200 (.node 43385181840 (.leaf 43230947760) .empty) (.leaf 43854536880)) (.node 44230586400 (.leaf 44167097520) (.leaf 44378727120))) (.node 45045360360 (.node 44696171520 (.leaf 44535007440) (.leaf 44995476240)) (.node 45195012720 (.leaf 45095244480) (.leaf 45215478000))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 61 11 32953080160) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 43174066320 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 61 11 32953080160) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 41291580330 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 61 11 32953080160) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 46636109520 (.node 46222256080 (.node 45601475920 (.node 45394549200 (.leaf 45294780960) .empty) (.leaf 46015329360)) (.node 46429182800 (.leaf 46413016650) (.leaf 46462656240))) (.node 46985298360 (.node 46833630480 (.leaf 46791304560) (.leaf 46843036240)) (.node 47045260080 (.leaf 47024097120) (.leaf 47256889680))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 61 11 32953080160) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 48975973200 (.node 48188059920 (.node 47780672940 (.node 47655962640 (.leaf 47456426160) .empty) (.leaf 47855499120)) (.node 48506618160 (.leaf 48352384080) (.leaf 48576047520))) (.node 49584815280 (.node 49352022720 (.leaf 49288533840) (.leaf 49500163440)) (.node 49694364720 (.leaf 49656443760) (.leaf 49817607840))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 61 11 32953080160) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 47431484100 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 61 11 32953080160) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 50981570640 (.node 50360790480 (.node 50316449040 (.node 50216680800 (.leaf 50166796680) .empty) (.leaf 50336914320)) (.node 50722912240 (.leaf 50515985520) (.leaf 50859048240))) (.node 51534452970 (.node 51136765680 (.leaf 51017384880) (.leaf 51343692400)) (.node 51584092560 (.leaf 51550619120) (.leaf 51757545840))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 61 11 32953080160) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 52777398960 (.node 52166696400 (.node 52106734680 (.node 51964472560 (.leaf 51955066800) .empty) (.leaf 52145533440)) (.node 52552920420 (.leaf 52378326000) (.leaf 52577862480))) (.node 53697483840 (.node 52976935440 (.leaf 52902109260) (.leaf 53309496240)) (.node 54097409520 (.leaf 53920576710) (.leaf 54111337280))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 61 11 32953080160) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 51912740880 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 61 11 32953080160) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 50116912560 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 61 11 32953080160) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 45239354160 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 61 11 32953080160) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 17326417680 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 61 11 32953080160) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 55288233000 (.node 54833229360 (.node 54777880080 (.node 54706251600 (.leaf 54621599760) .empty) (.leaf 54815801040)) (.node 55138580640 (.leaf 54939044160) (.leaf 55238348880))) (.node 55637421840 (.node 55458350640 (.node 55437885360 (.leaf 55338117120) .empty) (.leaf 55482226800)) (.node 55980484560 (.leaf 55844348560) (.leaf 56103006960))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 61 11 32953080160) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 57085908880 (.node 56705528880 (.node 56655889290 (.node 56465128720 (.leaf 56258202000) .empty) (.leaf 56672055440)) (.node 57034177200 (.leaf 56878982160) (.leaf 57076503120))) (.node 57674356740 (.node 57288132720 (.leaf 57266969760) (.leaf 57499762320)) (.node 57898835280 (.leaf 57699298800) (.leaf 58023545580))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 61 11 32953080160) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 56138821200 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 61 11 32953080160) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 59594895360 (.node 58818920160 (.node 58430932560 (.node 58332914640 (.leaf 58098371760) .empty) (.leaf 58469731320)) (.node 59051712720 (.leaf 59042013030) (.leaf 59232773600))) (.node 59937237360 (.node 59827687920 (.leaf 59743036080) (.leaf 59899316400)) (.node 60060480480 (.leaf 59954665680) (.leaf 60260016960))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 61 11 32953080160) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 61793491760 (.node 60758858160 (.node 60579786960 (.node 60459553440 (.leaf 60409669320) .empty) (.leaf 60603663120)) (.node 61260257520 (.leaf 61224443280) (.leaf 61379638320))) (.node 62197939440 (.node 62000418480 (.leaf 61940728080) (.leaf 62155613520)) (.node 62388406080 (.leaf 62207345200) (.leaf 62409569040))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 61 11 32953080160) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 60359785200 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 61 11 32953080160) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 58047509520 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 61 11 32953080160) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 63591167640 (.node 63168945840 (.node 63020271600 (.node 62820735120 (.leaf 62795793060) .empty) (.leaf 63144981900)) (.node 63454350960 (.leaf 63219808080) (.leaf 63552368880))) (.node 64864472400 (.node 64173149040 (.node 64163449350 (.leaf 63940356480) .empty) (.leaf 64354209920)) (.node 65020752720 (.leaf 64949124240) (.leaf 65058673680))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 61 11 32953080160) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 65806781040 (.node 65531105640 (.node 65381453280 (.node 65281685040 (.leaf 65181916800) .empty) (.leaf 65481221520)) (.node 65701223280 (.leaf 65580989760) (.leaf 65725099440))) (.node 66400654320 (.node 66345879600 (.leaf 65880294480) (.leaf 66381693840)) (.node 66914928080 (.leaf 66501074640) (.leaf 67062164400))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 61 11 32953080160) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 65076102000 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 61 11 32953080160) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 68266418220 (.node 67742634960 (.node 67509842400 (.node 67328781520 (.leaf 67277049840) .empty) (.leaf 67531005360)) (.node 67942171440 (.leaf 67917229380) (.leaf 68141707920))) (.node 68712603960 (.node 68518610160 (.leaf 68290382160) (.leaf 68673805200)) (.node 69284885670 (.leaf 69061792800) (.leaf 69294585360))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 61 11 32953080160) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 70652541960 (.node 70303353120 (.node 70070560560 (.node 69985908720 (.leaf 69889499680) .empty) (.leaf 70197538320)) (.node 70502889600 (.leaf 70403121360) (.leaf 70602657840))) (.node 71503130160 (.node 70928217360 (.leaf 70822659600) (.leaf 71467315920)) (.node 71622510960 (.leaf 71522090640) (.leaf 71671009410))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 61 11 32953080160) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 69488579160 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 61 11 32953080160) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 67121854800 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 61 11 32953080160) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 62621198640 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 61 11 32953080160) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 73063607760 (.node 72631278720 (.node 72398486160 (.node 72243291120 (.leaf 72183600720) .empty) (.leaf 72450217840)) (.node 72864071280 (.leaf 72652441680) (.leaf 73038665700))) (.node 73795241520 (.node 73411818480 (.node 73280647440 (.leaf 73263144240) .empty) (.leaf 73640046480)) (.node 74183229120 (.leaf 73834040280) (.leaf 74406321990))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 61 11 32953080160) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 75724094160 (.node 75318974640 (.node 75107345040 (.node 75010936000 (.leaf 74753799120) .empty) (.leaf 75191996880)) (.node 75524557680 (.leaf 75424789440) (.leaf 75624325920))) (.node 76624566480 (.node 75944095920 (.leaf 75773978280) (.leaf 76588752240)) (.node 76743947280 (.leaf 76643526960) (.leaf 76792445730))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 61 11 32953080160) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 74416021680 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 61 11 32953080160) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 77985507600 (.node 77773878000 (.node 77571654160 (.node 77364727440 (.leaf 77305037040) .empty) (.leaf 77752715040)) (.node 77785971120 (.leaf 77778580880) (.leaf 77810913180))) (.node 78399361040 (.node 78185044080 (.leaf 78160102020) (.leaf 78384580560)) (.node 78606287760 (.leaf 78402083760) (.leaf 78761482800))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 61 11 32953080160) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 80645994000 (.node 80132372320 (.node 79537458000 (.node 79382262960 (.leaf 79304665440) .empty) (.leaf 79875235440)) (.node 80440410960 (.leaf 80313433200) (.leaf 80546225760))) (.node 80779018320 (.node 80745762240 (.leaf 80652040560) (.leaf 80754513840)) (.node 81710188560 (.leaf 80895414600) (.leaf 81746002800))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 61 11 32953080160) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 78955476600 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 61 11 32953080160) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 77157800720 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 61 11 32953080160) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 82895314320 (.node 82426473360 (.node 82136974920 (.node 81913882050 (.leaf 81865383600) .empty) (.leaf 82279237040)) (.node 82693090480 (.leaf 82486163760) (.leaf 82874151360))) (.node 83106943920 (.node 82907407440 (.leaf 82900017200) (.leaf 82932349500)) (.node 83306480400 (.leaf 83281538340) (.leaf 83506016880))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 61 11 32953080160) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 85318473240 (.node 84076912920 (.node 83787414480 (.node 83727724080 (.leaf 83688925320) .empty) (.leaf 83882919120)) (.node 84658894320 (.leaf 84503699280) (.leaf 84996671760))) (.node 85667662080 (.node 85561847280 (.leaf 85434869520) (.leaf 85567893840)) (.node 85773476880 (.leaf 85767430320) (.leaf 85867198560))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 61 11 32953080160) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 83520797360 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 61 11 32953080160) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 87452405040 (.node 86986819920 (.node 86831624880 (.node 86016850920 (.leaf 85900454640) .empty) (.leaf 86867439120)) (.node 87258411240 (.leaf 87035318370) (.leaf 87400673360))) (.node 87995587680 (.node 87607600080 (.leaf 87547909680) (.leaf 87814526800)) (.node 88021453520 (.leaf 88016750640) (.leaf 88028843760))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 61 11 32953080160) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 89421442110 (.node 88849160400 (.node 88427916720 (.node 88402974660 (.leaf 88228380240) .empty) (.leaf 88642233680)) (.node 89004355440 (.leaf 88908850800) (.leaf 89198349240))) (.node 90556305840 (.node 90118108080 (.leaf 89625135600) (.leaf 90439909560)) (.node 90689330160 (.leaf 90683283600) (.leaf 90789098400))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 61 11 32953080160) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 88053785820 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 61 11 32953080160) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 85875950160 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 61 11 32953080160) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 81764963280 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 61 11 32953080160) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 72036364400 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 61 11 32953080160) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 54473459040 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 61 11 32953080160) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (61 * maximumGapScale : ℕ) 21
      (11 * (maximumGapScale / 10) : ℕ) 82900017200 =
      [0, 4241997760, 6104338240, 12260408160, 15778162400, 24934669760, 26383156800, 40505905440, 41540539040, 50955704800, 51576484960, 53438825440, 56284067840, 56490994560, 56542726240, 56542726240, 89495806400, 92185853760, 107964016160, 120431351040, 122707544960] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 61 11 82900017200 = 32953080160 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 61 11 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 61 11 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 61 11 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 61 11 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 61 11 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 61 11 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 61 11 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 61 11 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 61 11 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 61 11 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 61 11 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 61 11 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 61 11 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 61 11 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 61 11 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 61 11 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 61 11 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 61 11 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 61 11 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 61 11 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 61 11 20 phases = true := by
  decide +kernel

theorem exactSample_61_11 :
    ramseyMaxGap ((61 : ℕ) : ℝ) 21 (((11 : ℕ) : ℝ)/10) =
      ((32953080160 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 61 11 (by decide) 32953080160 82900017200 phases ?_ phasesBound witnessGap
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
