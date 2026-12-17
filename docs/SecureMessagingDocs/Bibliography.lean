import VersoManual
import VersoBlueprint

open Verso.Genre Manual

@[bib "ACD19"]
def ACD19 : Verso.Genre.Manual.Bibliography.Citable := .inProceedings
  { title := inlines!"The Double Ratchet: Security Notions, Proofs, and Modularization for the Signal Protocol"
  , authors := #[inlines!"Joël Alwen", inlines!"Sandro Coretti", inlines!"Yevgeniy Dodis"]
  , year := 2019
  , booktitle := inlines!"EUROCRYPT 2019"
  , url := some "https://eprint.iacr.org/2018/1037" }

@[bib "TR25"]
def TR25 : Verso.Genre.Manual.Bibliography.Citable := .inProceedings
  { title := inlines!"Triple Ratchet: A Bandwidth-Efficient Hybrid-Secure Signal Protocol"
  , authors := #[inlines!"Yevgeniy Dodis", inlines!"Daniel Jost", inlines!"Shuichi Katsumata", inlines!"Thomas Prest", inlines!"Rolfe Schmidt"]
  , year := 2025
  , booktitle := inlines!"EUROCRYPT 2025"
  , url := some "https://eprint.iacr.org/2025/078" }

@[bib "SCKA25"]
def SCKA25 : Verso.Genre.Manual.Bibliography.Citable := .inProceedings
  { title := inlines!"How to Compare Bandwidth-Constrained Two-Party Secure Messaging Protocols: A Quest for a More Efficient and Secure Post-Quantum Protocol"
  , authors := #[inlines!"Benedikt Auerbach", inlines!"Yevgeniy Dodis", inlines!"Daniel Jost", inlines!"Shuichi Katsumata", inlines!"Rolfe Schmidt"]
  , year := 2025
  , booktitle := inlines!"USENIX Security 2025"
  , url := some "https://eprint.iacr.org/2025/2267" }

@[bib "BN00"]
def BN00 : Verso.Genre.Manual.Bibliography.Citable := .inProceedings
  { title := inlines!"Authenticated Encryption: Relations among Notions and Analysis of the Generic Composition Paradigm"
  , authors := #[inlines!"Mihir Bellare", inlines!"Chanathip Namprempre"]
  , year := 2000
  , booktitle := inlines!"ASIACRYPT 2000"
  , url := some "https://eprint.iacr.org/2000/025" }

@[bib "Rog02"]
def Rog02 : Verso.Genre.Manual.Bibliography.Citable := .inProceedings
  { title := inlines!"Authenticated-Encryption with Associated-Data"
  , authors := #[inlines!"Phillip Rogaway"]
  , year := 2002
  , booktitle := inlines!"CCS 2002"
  , url := some "https://web.cs.ucdavis.edu/~rogaway/papers/ad.pdf" }

@[bib "NRS14"]
def NRS14 : Verso.Genre.Manual.Bibliography.Citable := .inProceedings
  { title := inlines!"Reconsidering Generic Composition"
  , authors := #[inlines!"Chanathip Namprempre", inlines!"Phillip Rogaway", inlines!"Thomas Shrimpton"]
  , year := 2014
  , booktitle := inlines!"EUROCRYPT 2014"
  , url := some "https://eprint.iacr.org/2014/206" }

@[bib "Ros26"]
def Ros26 : Verso.Genre.Manual.Bibliography.Citable := .article
  { title := inlines!"The Joy of Cryptography: An Undergraduate Course in Provable Security"
  , authors := #[inlines!"Mike Rosulek"]
  , journal := inlines!"MIT Press, online edition"
  , year := 2026
  , month := none
  , volume := inlines!""
  , number := inlines!""
  , url := some "https://joyofcryptography.com" }

@[bib "BS23"]
def BS23 : Verso.Genre.Manual.Bibliography.Citable := .article
  { title := inlines!"A Graduate Course in Applied Cryptography"
  , authors := #[inlines!"Dan Boneh", inlines!"Victor Shoup"]
  , journal := inlines!"Version 0.6"
  , year := 2023
  , month := none
  , volume := inlines!""
  , number := inlines!""
  , url := some "https://crypto.stanford.edu/~dabo/cryptobook/BonehShoup_0_6.pdf" }

@[bib "MV04"]
def MV04 : Verso.Genre.Manual.Bibliography.Citable := .inProceedings
  { title := inlines!"The Security and Performance of the Galois/Counter Mode (GCM) of Operation"
  , authors := #[inlines!"David A. McGrew", inlines!"John Viega"]
  , year := 2004
  , booktitle := inlines!"INDOCRYPT 2004"
  , url := some "https://eprint.iacr.org/2004/193" }

@[bib "IOM12"]
def IOM12 : Verso.Genre.Manual.Bibliography.Citable := .inProceedings
  { title := inlines!"Breaking and Repairing GCM Security Proofs"
  , authors := #[inlines!"Tetsu Iwata", inlines!"Keisuke Ohashi", inlines!"Kazuhiko Minematsu"]
  , year := 2012
  , booktitle := inlines!"CRYPTO 2012"
  , url := some "https://eprint.iacr.org/2012/438" }

@[bib "BR06"]
def BR06 : Verso.Genre.Manual.Bibliography.Citable := .inProceedings
  { title := inlines!"The Security of Triple Encryption and a Framework for Code-Based Game-Playing Proofs"
  , authors := #[inlines!"Mihir Bellare", inlines!"Phillip Rogaway"]
  , year := 2006
  , booktitle := inlines!"EUROCRYPT 2006"
  , url := some "https://eprint.iacr.org/2004/331" }

@[bib "NIST-GCM"]
def NIST_GCM : Verso.Genre.Manual.Bibliography.Citable := .article
  { title := inlines!"Recommendation for Block Cipher Modes of Operation: Galois/Counter Mode (GCM) and GMAC"
  , authors := #[inlines!"Morris Dworkin"]
  , journal := inlines!"NIST Special Publication"
  , year := 2007
  , month := some (inlines!"November")
  , volume := inlines!"800-38D"
  , number := inlines!""
  , url := some "https://csrc.nist.gov/pubs/sp/800/38/d/final" }

@[bib "RS60"]
def RS60 : Verso.Genre.Manual.Bibliography.Citable := .article
  { title := inlines!"Polynomial Codes over Certain Finite Fields"
  , authors := #[inlines!"Irving S. Reed", inlines!"Gustave Solomon"]
  , journal := inlines!"Journal of the Society for Industrial and Applied Mathematics"
  , year := 1960
  , month := some (inlines!"June")
  , volume := inlines!"8"
  , number := inlines!"2"
  , url := some "https://doi.org/10.1137/0108018" }

@[bib "RFC5510"]
def RFC5510 : Verso.Genre.Manual.Bibliography.Citable := .article
  { title := inlines!"Reed-Solomon Forward Error Correction (FEC) Schemes"
  , authors := #[inlines!"J. Lacan", inlines!"V. Roca", inlines!"J. Peltotalo", inlines!"S. Peltotalo"]
  , journal := inlines!"RFC"
  , year := 2009
  , month := some (inlines!"April")
  , volume := inlines!"5510"
  , number := inlines!""
  , url := some "https://datatracker.ietf.org/doc/rfc5510/" }

@[bib "SPQR-ENC"]
def SPQR_ENC : Verso.Genre.Manual.Bibliography.Citable := .article
  { title := inlines!"Sparse Post Quantum Ratchet: Encoding Layer"
  , authors := #[inlines!"Signal"]
  , journal := inlines!"SparsePostQuantumRatchet"
  , year := 2025
  , month := none
  , volume := inlines!""
  , number := inlines!""
  , url := some "https://github.com/signalapp/SparsePostQuantumRatchet/tree/main/src/encoding" }

@[bib "MLKEM-Braid"]
def MLKEM_Braid : Verso.Genre.Manual.Bibliography.Citable := .article
  { title := inlines!"The ML-KEM Braid Protocol"
  , authors := #[inlines!"Rolfe Schmidt"]
  , journal := inlines!"Signal Specifications"
  , year := 2025
  , month := none
  , volume := inlines!""
  , number := inlines!""
  , url := some "https://signal.org/docs/specifications/mlkembraid/" }

@[bib "SPQR"]
def SPQR : Verso.Genre.Manual.Bibliography.Citable := .article
  { title := inlines!"Sparse Post Quantum Ratchet"
  , authors := #[inlines!"Signal"]
  , journal := inlines!"SparsePostQuantumRatchet"
  , year := 2025
  , month := none
  , volume := inlines!""
  , number := inlines!""
  , url := some "https://github.com/signalapp/SparsePostQuantumRatchet" }

@[bib "BCDMNNRS16"]
def BCDMNNRS16 : Verso.Genre.Manual.Bibliography.Citable := .inProceedings
  { title := inlines!"Frodo: Take off the ring! Practical, Quantum-Secure Key Exchange from LWE"
  , authors := #[inlines!"Joppe Bos", inlines!"Craig Costello", inlines!"Léo Ducas",
      inlines!"Ilya Mironov", inlines!"Michael Naehrig", inlines!"Valeria Nikolaenko",
      inlines!"Ananth Raghunathan", inlines!"Douglas Stebila"]
  , year := 2016
  , booktitle := inlines!"ACM CCS 2016"
  , url := some "https://eprint.iacr.org/2016/659" }

@[bib "FrodoKEM"]
def FrodoKEM : Verso.Genre.Manual.Bibliography.Citable := .article
  { title := inlines!"FrodoKEM: A CCA-Secure Learning With Errors Key Encapsulation Mechanism"
  , authors := #[inlines!"Lewis Glabush", inlines!"Patrick Longa", inlines!"Michael Naehrig", inlines!"Chris Peikert", inlines!"Douglas Stebila", inlines!"Fernando Virdia"]
  , journal := inlines!"IACR Communications in Cryptology"
  , year := 2025
  , month := none
  , volume := inlines!"2"
  , number := inlines!"3"
  , url := some "https://cic.iacr.org/p/2/3/25" }

@[bib "LBES26"]
def LBES26 : Verso.Genre.Manual.Bibliography.Citable := .article
  { title := inlines!"FrodoKEM: key encapsulation from learning with errors"
  , authors := #[inlines!"Patrick Longa", inlines!"Joppe W. Bos",
      inlines!"Stephan Ehlen", inlines!"Douglas Stebila"]
  , journal := inlines!"IETF Internet-Draft"
  , year := 2026
  , month := some (inlines!"June")
  , volume := inlines!""
  , number := inlines!"draft-longa-cfrg-frodokem-03"
  , url := some "https://datatracker.ietf.org/doc/html/draft-longa-cfrg-frodokem-03" }

@[bib "FIPS203"]
def FIPS203 : Verso.Genre.Manual.Bibliography.Citable := .article
  { title := inlines!"Module-Lattice-Based Key-Encapsulation Mechanism Standard"
  , authors := #[inlines!"NIST"]
  , journal := inlines!"NIST Federal Information Processing Standards"
  , year := 2024
  , month := some (inlines!"August")
  , volume := inlines!"FIPS 203"
  , number := inlines!""
  , url := some "https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.203.pdf" }
