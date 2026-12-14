import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 1309458150 (.node 502341840 (.node 432329040 (.node 232792560 (.leaf 105814800) .empty) (.leaf 439719280)) (.node 853572720 (.leaf 825355440) (.leaf 931170240))) (.node 1687746060 (.node 1435554120 (.node 1430011440 (.leaf 1422621200) .empty) (.leaf 1629547920)) (.node 1939938000 (.leaf 1928852640) (.leaf 2327925600))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 53 61 29398374720) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 3491888400 (.node 3026303280 (.node 2896974080 (.node 2893278960 (.leaf 2427693840) .empty) (.leaf 2928285360)) (.node 3375492120 (.leaf 3195606960) (.leaf 3388425040))) (.node 3915147600 (.node 3879876000 (.leaf 3753780030) (.leaf 3890961360)) (.node 4132067940 (.leaf 3957473520) (.leaf 4356546480))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 53 61 29398374720) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 2405523120 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 53 61 29398374720) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 5354228880 (.node 4862777920 (.node 4655851200 (.node 4634688240 (.leaf 4384259880) .empty) (.leaf 4855387680)) (.node 5210971920 (.leaf 4888643760) (.leaf 5282600400))) (.node 5640742800 (.node 5497485840 (.leaf 5425857360) (.leaf 5569114320)) (.node 5819814000 (.leaf 5712371280) (.leaf 5936210280))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 53 61 29398374720) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 6614047440 (.node 6324197880 (.node 6130204080 (.node 6073769520 (.leaf 6052606560) .empty) (.leaf 6198101910)) (.node 6351911280 (.leaf 6337130800) (.leaf 6576389820))) (.node 6996029040 (.node 6828581760 (.leaf 6817496400) (.leaf 6906179280)) (.node 7243956720 (.leaf 7216569360) (.leaf 7283081520))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 53 61 29398374720) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 5984138160 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 53 61 29398374720) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 4371326960 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 53 61 29398374720) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 9020711700 (.node 8302934640 (.node 8264135880 (.node 7682154480 (.leaf 7332965640) .empty) (.leaf 8280763920)) (.node 8768519760 (.leaf 8380532160) (.leaf 8779605120))) (.node 9278446320 (.node 9234104880 (.node 9163561680 (.leaf 9078909840) .empty) (.leaf 9272903640)) (.node 9421972560 (.leaf 9285836560) (.leaf 9544494960))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 53 61 29398374720) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 10741713840 (.node 10602642960 (.node 9854885040 (.node 9777287520 (.leaf 9751421680) .empty) (.leaf 9883102320)) (.node 10708457760 (.leaf 10630860240) (.leaf 10734323600))) (.node 11251640400 (.node 11207298960 (.leaf 10941250320) (.leaf 11212841640)) (.node 11406835440 (.leaf 11322183600) (.leaf 11465033580))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 53 61 29398374720) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 9744031440 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 53 61 29398374720) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 12703822560 (.node 12182810640 (.node 12041724240 (.node 11843321490 (.leaf 11717225520) .empty) (.leaf 12105213120)) (.node 12221609400 (.leaf 12204981360) (.leaf 12611879280))) (.node 13202663760 (.node 13152779640 (.leaf 12803590800) (.leaf 13165712560)) (.node 13269175920 (.leaf 13241788560) (.leaf 13489716240))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 53 61 29398374720) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 14411975760 (.node 14148614480 (.node 13871697840 (.node 13668248880 (.leaf 13657163520) .empty) (.leaf 13909355460)) (.node 14287643370 (.leaf 14161547400) (.leaf 14355541200))) (.node 14773374000 (.node 14665931280 (.leaf 14501607120) (.leaf 14701745520)) (.node 14916630960 (.leaf 14845002480) (.leaf 14988259440))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 53 61 29398374720) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 13579566000 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 53 61 29398374720) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 11706140160 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 53 61 29398374720) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 7320032720 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 53 61 29398374720) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 16129198800 (.node 15829894080 (.node 15597101520 (.node 15203144880 (.leaf 15131516400) .empty) (.leaf 15630357600)) (.node 15915659760 (.leaf 15851057040) (.leaf 16114418320))) (.node 16731965250 (.node 16570597680 (.node 16528271760 (.leaf 16353677340) .empty) (.leaf 16605869280)) (.node 17097320240 (.leaf 16993856880) (.leaf 17110253160))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 53 61 29398374720) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 18390612240 (.node 18058051440 (.node 17592466320 (.node 17588771200 (.leaf 17304246960) .empty) (.leaf 17614637040)) (.node 18157819680 (.leaf 18080222160) (.leaf 18274215960))) (.node 18797999220 (.node 18556892640 (.leaf 18545807280) (.leaf 18571673120)) (.node 19050191160 (.leaf 18856197360) (.leaf 19055733840))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 53 61 29398374720) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 17290138320 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 53 61 29398374720) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 20499438960 (.node 20046026000 (.node 19869529680 (.node 19554575040 (.leaf 19176287130) .empty) (.leaf 19983403440)) (.node 20252952720 (.leaf 20053416240) (.leaf 20379930480))) (.node 21099471120 (.node 20718537840 (.leaf 20519001360) (.leaf 21028927920)) (.node 21184122960 (.leaf 21129348240) (.leaf 21242321100))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 53 61 29398374720) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 22011829840 (.node 21819011760 (.node 21759257520 (.node 21620609010 (.leaf 21516683760) .empty) (.leaf 21804903120)) (.node 21982268880 (.leaf 21882500640) (.leaf 21998896920))) (.node 22538552400 (.node 22481110080 (.leaf 22409346960) (.leaf 22503280800)) (.node 22979951280 (.leaf 22580878320) (.leaf 22994731760))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 53 61 29398374720) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 21494513040 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 53 61 29398374720) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 19063124080 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 53 61 29398374720) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 24335776080 (.node 23938834920 (.node 23460316880 (.node 23356853520 (.leaf 23279256000) .empty) (.leaf 23686642980)) (.node 24192519120 (.leaf 23977633680) (.leaf 24264147600))) (.node 48919693680 (.node 24443218800 (.leaf 24407404560) (.leaf 48900131280)) (.node 49429620240 (.leaf 49119230160) (.leaf 49500163440))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 53 61 29398374720) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 50360790480 (.node 50159949840 (.node 49895205360 (.node 49643013420 (.leaf 49584815280) .empty) (.leaf 50021301330)) (.node 50219704080 (.leaf 50205595440) (.leaf 50283192960))) (.node 50789859120 (.node 50399589240 (.leaf 50382961200) (.leaf 50412522160)) (.node 50881802400 (.leaf 50878107280) (.leaf 50903973120))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 53 61 29398374720) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 49530040560 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 53 61 29398374720) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 52378326000 (.node 51835143360 (.node 51679948320 (.node 51380643600 (.leaf 50981570640) .empty) (.leaf 51757545840)) (.node 52087335300 (.leaf 51861009200) (.leaf 52339527240))) (.node 52736468400 (.node 52465623210 (.leaf 52451839440) (.leaf 52664839920)) (.node 52843911120 (.leaf 52808096880) (.leaf 52879725360))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 53 61 29398374720) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 54307178640 (.node 53808337440 (.node 53166239280 (.node 53094610800 (.leaf 53022982320) .empty) (.leaf 53309496240)) (.node 54029036880 (.leaf 54007873920) (.leaf 54292398160))) (.node 54783849120 (.node 54706251600 (.leaf 54531657180) (.leaf 54748577520)) (.node 54877782960 (.leaf 54806019840) (.leaf 55171836720))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 53 61 29398374720) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 52951353840 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 53 61 29398374720) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 50939244720 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 53 61 29398374720) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 23258093040 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 53 61 29398374720) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 15059887920 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 53 61 29398374720) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 56157781680 (.node 55482226800 (.node 55404629280 (.node 55304861040 (.leaf 55288233000) .empty) (.leaf 55468118160)) (.node 55792616880 (.leaf 55770446160) (.leaf 56044808820))) (.node 56787690960 (.node 56568592080 (.node 56258202000 (.leaf 56187658800) .empty) (.leaf 56768128560)) (.node 57034177200 (.leaf 56907199440) (.leaf 57233713680))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 53 61 29398374720) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 58489130700 (.node 58224005840 (.node 58047509520 (.node 57732554880 (.leaf 57417600240) .empty) (.leaf 58110842790)) (.node 58236938760 (.leaf 58231396080) (.leaf 58430932560))) (.node 58945526640 (.node 58741322640 (.leaf 58715456800) (.leaf 58896517680)) (.node 59229078480 (.leaf 59206907760) (.leaf 59277450960))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 53 61 29398374720) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 57241103920 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 53 61 29398374720) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 60555164670 (.node 60160248720 (.node 59982882960 (.node 59698358720 (.leaf 59694663600) .empty) (.leaf 59996991600)) (.node 60189809680 (.leaf 60176876760) (.leaf 60293273040))) (.node 60933452580 (.node 60716532240 (.leaf 60681260640) (.leaf 60758858160)) (.node 61172711600 (.leaf 61157931120) (.leaf 61371470160))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 53 61 29398374720) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 62585384400 (.node 62298870480 (.node 62155613520 (.node 61656772320 (.leaf 61457235840) .empty) (.leaf 62227242000)) (.node 62442127440 (.leaf 62370498960) (.leaf 62513755920))) (.node 62999486550 (.node 62657012880 (.leaf 62621198640) (.leaf 62931588720)) (.node 63125582520 (.leaf 63086783760) (.leaf 63138515440))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 53 61 29398374720) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 61436072880 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 53 61 29398374720) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 59672492880 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 53 61 29398374720) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 64483539120 (.node 64017954000 (.node 63629966400 (.node 63618881040 (.leaf 63415432080) .empty) (.leaf 63707563920)) (.node 64084466160 (.leaf 64045341360) (.leaf 64121417360))) (.node 65082148560 (.node 64675250640 (.node 64587002480 (.leaf 64583307360) .empty) (.leaf 65065520520)) (.node 65181916800 (.leaf 65104319280) (.leaf 65245405680))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 53 61 29398374720) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 66074288280 (.node 65822096340 (.node 65569904400 (.node 65443808430 (.leaf 65439213840) .empty) (.leaf 65580989760)) (.node 65964946320 (.leaf 65880294480) (.leaf 66035489520))) (.node 66552806320 (.node 66345879600 (.leaf 66079830960) (.leaf 66545416080)) (.node 66656269680 (.leaf 66578672160) (.leaf 66684486960))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 53 61 29398374720) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 65305159920 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 53 61 29398374720) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 68008683600 (.node 67742634960 (.node 67509842400 (.node 67432244880 (.leaf 67404027600) .empty) (.leaf 67626238680)) (.node 67888130310 (.leaf 67865157360) (.leaf 68001293360))) (.node 68266418220 (.node 68123568240 (.leaf 68014226280) (.leaf 68208220080)) (.node 68518610160 (.leaf 68507524800) (.leaf 68906597760))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 53 61 29398374720) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 70493819760 (.node 69967097200 (.node 69604975440 (.node 69022994040 (.leaf 69006366000) .empty) (.leaf 69954164280)) (.node 70458548160 (.leaf 70070560560) (.leaf 70469633520))) (.node 70935218640 (.node 70673082480 (.leaf 70536145680) (.leaf 70710740100)) (.node 70962932040 (.leaf 70949999120) (.leaf 71156925840))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 53 61 29398374720) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 68984195280 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 53 61 29398374720) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 67018391440 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 53 61 29398374720) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 63377774460 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 53 61 29398374720) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 71861272560 (.node 71467315920 (.node 71434059840 (.node 71302991760 (.leaf 71234523360) .empty) (.leaf 71441450080)) (.node 71718015600 (.leaf 71646387120) (.leaf 71789644080))) (.node 72398486160 (.node 72076158000 (.node 72004529520 (.leaf 71932901040) .empty) (.leaf 72147786480)) (.node 72431742240 (.leaf 72424352000) (.leaf 72562810320))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 53 61 29398374720) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 73396168560 (.node 72930583440 (.node 72902870040 (.node 72708876240 (.leaf 72652441680) .empty) (.leaf 72915802960)) (.node 73329656400 (.leaf 73155061980) (.leaf 73371982320))) (.node 73898704880 (.node 73533349890 (.leaf 73407253920) (.leaf 73795241520)) (.node 74260826640 (.leaf 73911637800) (.leaf 74358844560))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 53 61 29398374720) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 72631278720 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 53 61 29398374720) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 75851575800 (.node 75347191920 (.node 74881606800 (.node 74859436080 (.leaf 74842808040) .empty) (.leaf 74959204320)) (.node 75599383860 (.leaf 75358277280) (.leaf 75657582000))) (.node 76355959680 (.node 75864508720 (.leaf 75857118480) (.leaf 75977671770)) (.node 76461774480 (.leaf 76433557200) (.leaf 76847410640))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 53 61 29398374720) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 77930732880 (.node 77519922480 (.node 77287129920 (.node 77181315120 (.leaf 77054337360) .empty) (.leaf 77320386000)) (.node 77830312560 (.leaf 77785971120) (.leaf 77900855760))) (.node 78421993650 (.node 78043705740 (.leaf 77985507600) (.leaf 78295897680)) (.node 78560642160 (.leaf 78426588240) (.leaf 78620396400))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 53 61 29398374720) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 76854800880 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 53 61 29398374720) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 74393850960 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 53 61 29398374720) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 79382262960 (.node 79278799600 (.node 78800281560 (.node 78783653520 (.leaf 78761482800) .empty) (.leaf 79190551440)) (.node 79304665440 (.leaf 79282494720) (.leaf 79339937040))) (.node 79964244360 (.node 79820460720 (.leaf 79781335920) (.leaf 79847848080)) (.node 80158238160 (.leaf 80080640640) (.leaf 80235835680))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 53 61 29398374720) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 81137160720 (.node 80779018320 (.node 80727286640 (.node 80488027620 (.leaf 80261701520) .empty) (.leaf 80740219560)) (.node 80866315530 (.leaf 80852531760) (.leaf 80934213360))) (.node 81352046160 (.node 81244603440 (.leaf 81208789200) (.leaf 81280417680)) (.node 81495303120 (.leaf 81423674640) (.leaf 81566931600))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 53 61 29398374720) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 80246921040 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 53 61 29398374720) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 83149269840 (.node 82693090480 (.node 82408566240 (.node 82209029760 (.leaf 81710188560) .empty) (.leaf 82429729200)) (.node 82932349500 (.leaf 82707870960) (.leaf 83106943920))) (.node 83572529040 (.node 83206712160 (.leaf 83184541440) (.leaf 83310637410)) (.node 83688925320 (.leaf 83675992400) (.leaf 83705553360))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 53 61 29398374720) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 85188383280 (.node 84658894320 (.node 84193309200 (.node 84171138480 (.leaf 83882919120) .empty) (.leaf 84588351120)) (.node 84969284400 (.leaf 84920275440) (.leaf 85150345280))) (.node 85634406000 (.node 85434869520 (.leaf 85376671380) (.leaf 85628863320)) (.node 85818292560 (.leaf 85641796240) (.leaf 86133247200))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 53 61 29398374720) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 83868810480 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 53 61 29398374720) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 81638560080 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 53 61 29398374720) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 78683885280 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 53 61 29398374720) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 71213360400 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 53 61 29398374720) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 55275300080 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 53 61 29398374720) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (53 * maximumGapScale : ℕ) 21
      (61 * (maximumGapScale / 10) : ℕ) 74859436080 =
      [0, 332560800, 10974506400, 13967553600, 17758746720, 17958283200, 26671376160, 26737888320, 34320274560, 40239856800, 49285510560, 52212045600, 52212045600, 81610420320, 90257001120, 96243095520, 97240777920, 102096165600, 102162677760, 113868817920, 116861865120] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 53 61 74859436080 = 29398374720 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 53 61 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 53 61 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 53 61 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 53 61 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 53 61 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 53 61 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 53 61 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 53 61 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 53 61 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 53 61 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 53 61 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 53 61 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 53 61 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 53 61 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 53 61 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 53 61 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 53 61 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 53 61 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 53 61 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 53 61 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 53 61 20 phases = true := by
  decide +kernel

theorem exactSample_53_61 :
    ramseyMaxGap ((53 : ℕ) : ℝ) 21 (((61 : ℕ) : ℝ)/10) =
      ((29398374720 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 53 61 (by decide) 29398374720 74859436080 phases ?_ phasesBound witnessGap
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
