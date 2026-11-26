"""Sauvegarde de la base UPVac (upvac.db), sans arrêter le serveur.

Utilisation :
    .venv\\Scripts\\python.exe sauvegarde.py                 -> copie dans le dossier "sauvegardes"
    .venv\\Scripts\\python.exe sauvegarde.py D:\\Sauvegardes  -> copie aussi dans un autre dossier
                                                             (clé USB, disque réseau…)

Chaque sauvegarde s'appelle upvac_AAAA-MM-JJ_HHhMM.db ; seules les 30 plus récentes sont gardées
dans chaque dossier. La copie passe par l'API de sauvegarde de SQLite : elle reste cohérente même
si quelqu'un enregistre une vente au même moment.
"""
import os
import sqlite3
import sys
from datetime import datetime

DOSSIER = os.path.dirname(os.path.abspath(__file__))
BASE = os.path.join(DOSSIER, "upvac.db")
A_GARDER = 30


def sauvegarder(destination):
    os.makedirs(destination, exist_ok=True)
    nom = datetime.now().strftime("upvac_%Y-%m-%d_%Hh%M.db")
    cible = os.path.join(destination, nom)
    source = sqlite3.connect(BASE)
    copie = sqlite3.connect(cible)
    with copie:
        source.backup(copie)
    source.close()
    copie.close()
    # contrôle : la copie s'ouvre et contient bien les tables
    verif = sqlite3.connect(cible)
    ok = verif.execute("PRAGMA integrity_check").fetchone()[0]
    verif.close()
    if ok != "ok":
        raise RuntimeError(f"copie invalide : {cible} ({ok})")
    anciennes = sorted(f for f in os.listdir(destination) if f.startswith("upvac_") and f.endswith(".db"))
    for f in anciennes[:-A_GARDER]:
        os.remove(os.path.join(destination, f))
    return cible


def main():
    if not os.path.exists(BASE):
        sys.exit(f"Base introuvable : {BASE}")
    destinations = [os.path.join(DOSSIER, "sauvegardes")] + sys.argv[1:]
    erreurs = 0
    for d in destinations:
        try:
            print(datetime.now().strftime("%Y-%m-%d %H:%M"), "sauvegarde OK :", sauvegarder(d))
        except Exception as e:   # un dossier indisponible (clé USB absente) ne bloque pas les autres
            erreurs += 1
            print(datetime.now().strftime("%Y-%m-%d %H:%M"), "ECHEC vers", d, ":", e)
    sys.exit(1 if erreurs else 0)


if __name__ == "__main__":
    main()
